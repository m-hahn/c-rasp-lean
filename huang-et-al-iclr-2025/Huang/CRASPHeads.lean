import Huang.CRASPMatrix

namespace Huang.CRASP
open Communication Transformer
noncomputable section
variable {σ P : Type} [Fintype P] {d : ℕ} {c : Context σ P} {w : ℕ → σ}
variable (F : Frame c w) (one live dst src : Fin d) (s : P → Vec d)
variable (hc : ∀ i, s i one = 1) (hl : ∀ i, s i live = bit (CRASP.live (c.index i)))

section
omit [Fintype P]
private theorem key_entry (shift : Bool) (i : P) (r : Fin d) :
    (((headLayer one live dst src shift).layer.heads 0).key.mulVec (s i)) r =
      if shift && r=one then s i one else 0 := by
  change applyRow (fun j => if shift && r=one then pick one j else 0) _ = _
  split <;> simp

private theorem query_entry (shift : Bool) (i : P) (r : Fin d) :
    (((headLayer one live dst src shift).layer.heads 0).query.mulVec (s i)) r =
      if shift && r=one then -2 * s i live else 0 := by
  change applyRow (fun j => if shift && r=one then (-2) * pick live j else 0) _ = _
  split <;> simp [applyRow,dot,pick,mul_ite,ite_mul]

private theorem value_entry (shift : Bool) (i : P) (r : Fin d) :
    (((headLayer one live dst src shift).layer.heads 0).value.mulVec (s i)) r =
      if r=dst then s i src else 0 := by
  change applyRow (fun j => if r=dst then pick src j else 0) _ = _
  split <;> simp

end

omit [Fintype P] in
include hc hl in
theorem head_score (shift : Bool) (i j : P) :
    (headLayer one live dst src shift).layer.score c s 0 i j =
      (if shift then (-2) * bit (CRASP.live (c.index i)) else 0) +
        (localScore shift (c.index i-c.index j) : ℤ) := by
  unfold Layer.score dot
  simp_rw [key_entry,query_entry]
  cases shift <;> simp [hc,hl,ILayer.layer,headLayer,ite_mul]

include hc hl in
theorem head_safe (shift : Bool) : (headLayer one live dst src shift).layer.Safe c margins s := by
  refine ⟨?_,fun u => u.elim0⟩
  intro h i j _
  have eq : h = 0 := Subsingleton.elim _ _
  subst h
  rw [head_score one live dst src s hc hl]
  cases shift <;> cases b : CRASP.live (c.index i) <;>
    simp only [Bool.false_eq_true,if_false,if_true,bit,mul_zero,mul_one,zero_add]
  all_goals first
    | exact Routing.integer_margin 0 margins _
    | simpa only [Int.cast_add,Int.cast_neg,Int.cast_ofNat] using
        Routing.integer_margin 0 margins (-2 + localScore true (c.index i-c.index j))

include F hc hl in
theorem head_average (shift : Bool) (i : P) (v : Stream σ) (hv : ∀ j, s j src = v w (c.index j)) :
    let L := (headLayer one live dst src shift).layer
    average (c.weights 0 (L.score c s 0) i) (fun j => s j src) =
      if shift then v w (c.index i-1) else
        (∑ j ∈ Finset.range (c.index i+1), v w j) / (c.index i+1) := by
  classical
  dsimp only
  rw [show (headLayer one live dst src shift).layer.score c s 0 = _ from
    funext (fun i => funext (head_score one live dst src s hc hl shift i))]
  simp only [hv]
  cases shift with
  | false =>
    simp only [localScore,Bool.false_and,Bool.false_eq_true,if_false,Int.cast_zero,add_zero,Context.weights,
      Routing.zero_weight,pow_zero,Nat.cast_one,average]
    simp_rw [apply_ite ((↑) : NNReal → ℝ),NNReal.coe_one,NNReal.coe_zero,ite_mul,one_mul,zero_mul]
    rw [F.prefix_sum i (v w), F.prefix_sum i (fun _ => 1)]
    simp
  | true =>
    let k := c.index i
    have hk : k < c.size := F.lt i
    let j₀ := F.order.symm ⟨k-1,by omega⟩
    have ix : c.index j₀ = k-1 := by rw [← F.index_eq]; simp [j₀]
    have inj {a b : P} (eq : c.index a = c.index b) : a = b :=
      F.order.injective (Fin.ext (by simpa only [F.index_eq] using eq))
    have weights (j : P) :
        c.weights 0 (fun i j => (if true then (-2)*bit (CRASP.live (c.index i)) else 0) +
          (localScore true (c.index i-c.index j) : ℤ)) i j = if j=j₀ then 1 else 0 := by
      by_cases hj : j=j₀
      · subst j
        have le : c.index j₀ ≤ c.index i := by change _ ≤ k; omega
        by_cases z : k=0
        · simp [Context.weights,le,show c.index j₀=0 by omega,show c.index i=0 from z,localScore,CRASP.live,bit,Routing.zero_weight]
        · have diff : c.index i-c.index j₀=1 := by change k-_=1; omega
          simp [Context.weights,le,diff,localScore,CRASP.live,bit,show c.index i≠0 from z,Routing.zero_weight]
      · by_cases le : c.index j ≤ c.index i
        · have ne : c.index j ≠ k-1 := fun eq => hj (inj (eq.trans ix.symm))
          have nz : k ≠ 0 := by change c.index j ≤ k at le; omega
          have diff : c.index i-c.index j≠1 := by change k-_≠1; omega
          have two : 2 ≤ c.size := by omega
          simpa [Context.weights,le,localScore,diff,CRASP.live,bit,show c.index i≠0 from nz,hj,
            Routing.magnitude] using Routing.off_weight 0 two
        · simp [Context.weights,le,hj]
    classical
    rw [show c.weights 0 _ i = _ from funext weights,
      Routing.average_single j₀ 1 one_ne_zero,ix]
    rfl

include F hc hl in
theorem head_next (shift : Bool) (i : P) (r : Fin d) (v : Stream σ) (hv : ∀ j, s j src = v w (c.index j)) :
    (headLayer one live dst src shift).layer.next c s i r = s i r +
      (if r=dst then (if shift then v w (c.index i-1) else
         (∑ j ∈ Finset.range (c.index i+1), v w j) / (c.index i+1)) else 0) := by
  simp only [Layer.next,Layer.resid,dot,Finset.univ_unique,Finset.sum_singleton]
  change s i r + average (c.weights 0 _ i) (fun j => _) + (∑ u : Fin 0, _) = _
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change s i r + average (c.weights 0 ((headLayer one live dst src shift).layer.score c s 0) i)
    (fun j => (((headLayer one live dst src shift).layer.heads 0).value.mulVec (s j)) r) = _
  simp_rw [value_entry]
  by_cases hr : r=dst
  · simp only [hr,if_true]
    rw [head_average F one live dst src s hc hl shift i v hv]
  · simp [hr,average]

end
end Huang.CRASP
