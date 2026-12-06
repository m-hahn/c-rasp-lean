import Huang.CRASPCircuit
import Huang.RoutingWeights
import Huang.Layers

namespace Huang.CRASP
open Communication Transformer
noncomputable section

def margins : Margins := ⟨1/2,1/4,1,by norm_num,by norm_num,by norm_num,by norm_num,by decide⟩

/-- All matrices in the compiler are integral. The predecessor head has a
single local bonus at lag one. -/
structure ILayer (d : ℕ) where
  key : Fin d → Fin d → ℤ
  query : Fin d → Fin d → ℤ
  value : Fin d → Fin d → ℤ
  shift : Bool
  hidden : ℕ
  A : Fin hidden → Fin d → ℤ
  bias : Fin hidden → ℤ
  B : Fin d → Fin hidden → ℤ
  act : Fin hidden → Activation

def localScore (shift : Bool) (l : ℕ) : ℤ := if shift && l = 1 then 2 else 0

def ILayer.layer {d} (l : ILayer d) : Layer d 1 where
  heads _ := ⟨fun i j => l.key i j,fun i j => l.query i j,fun i j => l.value i j,
    ⟨0,fun j => (localScore l.shift j : ℤ),2,by intro j hj; simp [localScore,show j ≠ 1 by omega]⟩⟩
  hidden := l.hidden
  A i j := l.A i j
  bias i := l.bias i
  B i j := l.B i j
  activation := l.act

def pick {d} (x j : Fin d) : ℤ := if x=j then 1 else 0

def applyRow {d} (r : Fin d → ℤ) (s : Vec d) : ℝ := dot (fun j => (r j : ℝ)) s

@[simp] theorem apply_pick {d} (x : Fin d) (s : Vec d) : applyRow (pick x) s = s x := by
  simp [applyRow,pick,dot,ite_mul]
@[simp] theorem apply_zero {d} (s : Vec d) : applyRow (fun _ => 0) s = 0 := by simp [applyRow,dot]

def combination {d} (a b : ℤ) (x y : Fin d) (j : Fin d) := a * pick x j + b * pick y j

theorem apply_combination {d} (a b : ℤ) (x y : Fin d) (s : Vec d) :
    applyRow (combination a b x y) s = a * s x + b * s y := by
  simp [applyRow,combination,dot,pick,add_mul,Finset.sum_add_distrib,ite_mul,mul_ite]

def gateLayer {d} (dst : Fin d) (g : Gate) (a b k : ℤ) (x y : Fin d) : ILayer d where
  key _ _ := 0
  query _ _ := 0
  value _ _ := 0
  shift := false
  hidden := 2
  A u j := if u = 0 then combination a b x y j else combination (-a) (-b) x y j
  bias u := if u=0 then k else -k
  B j u := if dst=j then (if u=0 then 1 else match g with | .linear => -1 | _ => 0) else 0
  act u := match g with | .step => if u=0 then .step else .relu | _ => .relu

def headLayer {d} (one live dst src : Fin d) (shift : Bool) : ILayer d where
  key i j := if shift && i=one then pick one j else 0
  query i j := if shift && i=one then (-2) * pick live j else 0
  value i j := if i=dst then pick src j else 0
  shift := shift
  hidden := 0
  A i := i.elim0
  B _ i := i.elim0
  bias i := i.elim0
  act i := i.elim0

variable {σ P : Type} [Fintype P] {d : ℕ} (c : Context σ P)

theorem gate_resid (dst : Fin d) (g a b k x y) (s : P → Vec d) :
    (gateLayer dst g a b k x y).layer.resid c s = s := by
  funext i j
  simp [Layer.resid,ILayer.layer,gateLayer,Matrix.mulVec,dotProduct,average]

theorem gate_input (dst : Fin d) (g a b k x y) (s : P → Vec d) (i : P) (u : Fin 2) :
    (gateLayer dst g a b k x y).layer.gate c s i u =
      if u=0 then a*s i x+b*s i y+k else -(a*s i x+b*s i y+k) := by
  rw [Layer.gate,gate_resid]
  by_cases h : u=0
  · simp only [ILayer.layer,gateLayer,h,if_true]
    change _ + applyRow _ _ = _
    rw [apply_combination]; ring
  · simp only [ILayer.layer,gateLayer,h,if_false,Int.cast_neg]
    change _ + applyRow _ _ = _
    rw [apply_combination]; push_cast; ring

theorem gate_next (dst : Fin d) (g a b k x y) (s : P → Vec d) (i : P) (j : Fin d) :
    (gateLayer dst g a b k x y).layer.next c s i j = s i j +
      (if dst=j then g.apply (a*s i x+b*s i y+k) else 0) := by
  simp only [Layer.next,gate_resid,gate_input,dot,Fin.sum_univ_two]
  by_cases h : dst=j <;> cases g <;> simp [ILayer.layer,gateLayer,Gate.apply,h]
  rcases le_total (0:ℝ) (a*s i x+b*s i y+k) with hz|hz <;>
    simp only [max_def] <;> split_ifs <;> linarith

theorem gate_safe (dst : Fin d) (g : Gate) (a b k : ℤ) (x y : Fin d) (s : P → Vec d)
    (margin : g = .step → ∀ i, margins.decision c.size ≤ |a*s i x+b*s i y+k|) :
    (gateLayer dst g a b k x y).layer.Safe c margins s := by
  constructor
  · intro _ i j _
    simpa [Layer.score,ILayer.layer,gateLayer,Matrix.mulVec,dotProduct,dot,localScore] using
      Routing.integer_margin 0 margins 0
  · intro u hg i
    rw [gate_input]
    fin_cases u <;> cases g <;> simp_all [gateLayer,ILayer.layer]

/-- Every context used to evaluate a word enumerates its physical positions
bijectively, even when the evaluator splits the word into two chunks. -/
structure Frame (c : Context σ P) (w : ℕ → σ) where
  order : P ≃ Fin c.size
  index_eq : ∀ j, (order j).val = c.index j
  token_eq : ∀ j, c.token j = token w (c.index j)

variable {c} {w : ℕ → σ} (F : Frame c w)

omit [Fintype P] in
include F in
theorem Frame.lt (i : P) : c.index i < c.size := F.index_eq i ▸ (F.order i).isLt

include F in
theorem Frame.prefix_sum (i : P) (f : ℕ → ℝ) :
    (∑ j, if c.index j ≤ c.index i then f (c.index j) else 0) =
      ∑ j ∈ Finset.range (c.index i+1), f j := by
  let g (j : ℕ) := if j ≤ c.index i then f j else 0
  change (∑ j, g (c.index j)) = _
  simp_rw [← F.index_eq]
  rw [F.order.sum_comp (fun j => g j.val), Fin.sum_univ_eq_sum_range]
  change (∑ j ∈ Finset.range c.size, if j ≤ c.index i then f j else 0) = _
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range]
  have := F.lt i
  rw [F.index_eq]
  omega

end
end Huang.CRASP
