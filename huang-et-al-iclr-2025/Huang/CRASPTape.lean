import Huang.CRASPHeads

namespace Huang.CRASP
open Communication Transformer
noncomputable section

def flag (b : Bool) : ℤ := if b then 1 else 0
@[simp] theorem cast_flag (b : Bool) : ((flag b : ℤ) : ℝ) = bit b := by cases b <;> simp [flag,bit]

variable {σ P : Type} {n d : ℕ}

def Op.embed : Op σ n → Option σ → ℤ
  | .input f, a => flag (f a)
  | _, _ => 0
def Op.position : Op σ n → ℕ → ℤ
  | .phase φ, i => flag (φ.test i)
  | _, _ => 0

def Op.layers (one live dst : Fin d) (slot : Fin n → Fin d) : Op σ n → List (ILayer d)
  | .input _ | .phase _ => []
  | .gate g a b k x y => [gateLayer dst g a b k (slot x) (slot y)]
  | .mean x => [headLayer one live dst (slot x) false]
  | .prev x => [headLayer one live dst (slot x) true]

variable [Fintype P] {c : Context σ P} {w : ℕ → σ} {np : Prop}

omit [Fintype P] in
theorem decision_le (F : Frame c w) (i : P) :
    margins.decision c.size ≤ 1 / (4 * ((c.index i : ℝ)+1)) := by
  have hn : (c.index i : ℝ)+1 ≤ c.size := by exact_mod_cast F.lt i
  have h := Nat.cast_nonneg (α:=ℝ) (c.index i)
  unfold Margins.decision margins
  dsimp only
  rw [pow_one,div_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem Op.correct (op : Op σ n) (src : Fin n → Stream σ) (ok : op.OK np src) (F : Frame c w)
    (one live dst : Fin d) (slot : Fin n → Fin d) (s : P → Vec d)
    (hc : ∀ i, s i one = 1) (hl : ∀ i, s i live = bit (CRASP.live (c.index i)))
    (hs : ∀ i j, s i (slot j) = src j w (c.index i))
    (fresh : ∀ i, s i dst = (op.embed (c.token i) : ℝ) + op.position (c.index i)) :
    let ls := (op.layers one live dst slot).map ILayer.layer
    safeRun c margins ls s ∧ ∀ i r, execute c ls s i r =
      if r=dst then op.out src w (c.index i) else s i r := by
  cases op with
  | input f =>
    refine ⟨trivial,fun i r => ?_⟩
    by_cases h : r=dst <;> simp [h,execute,layers,fresh,embed,position,F.token_eq,Op.out]
  | phase φ =>
    refine ⟨trivial,fun i r => ?_⟩
    by_cases h : r=dst <;> simp [h,execute,layers,fresh,embed,position,Op.out]
  | gate g a b k x y =>
    constructor
    · refine ⟨gate_safe c dst g a b k (slot x) (slot y) s ?_,trivial⟩
      rintro rfl i
      simp only [hs]
      exact (decision_le F i).trans (ok w (c.index i))
    · intro i r
      simp only [layers,List.map_cons,List.map_nil,execute,List.foldl_cons,List.foldl_nil,gate_next,hs]
      by_cases h : r=dst <;> simp [h,fresh,embed,position,Op.out,Ne.symm]
  | mean x | prev x =>
    refine ⟨⟨head_safe one live dst (slot x) s hc hl _,trivial⟩,fun i r => ?_⟩
    simp only [layers,List.map_cons,List.map_nil,execute,List.foldl_cons,List.foldl_nil,
      head_next F one live dst (slot x) s hc hl _ i r (src x) (fun j => hs j x)]
    by_cases h : r=dst <;> simp [h,fresh,embed,position,Op.out]

variable {xs : List (Stream σ)}

def Tape.embed : {ys : List (Stream σ)} → Tape σ np ys → Option σ → Fin ys.length → ℤ
  | _, .nil, _, i => i.elim0
  | _, .push prev op _, a, i => Fin.cases (op.embed a) (prev.embed a) i

def Tape.position : {ys : List (Stream σ)} → Tape σ np ys → ℕ → Fin ys.length → ℤ
  | _, .nil, _, i => i.elim0
  | _, .push prev op _, j, i => Fin.cases (op.position j) (prev.position j) i

def Tape.layers (one live : Fin d) : {ys : List (Stream σ)} → Tape σ np ys →
    (Fin ys.length → Fin d) → List (ILayer d)
  | _, .nil, _ => []
  | _, .push (xs:=ys) prev op _, slot =>
    let older := fun j : Fin ys.length => slot j.succ
    prev.layers one live older ++ op.layers one live (slot (0 : Fin (ys.length+1))) older

theorem safeRun_append (a b : List (Layer d 1)) (s : P → Vec d) :
    safeRun c margins (a++b) s ↔ safeRun c margins a s ∧ safeRun c margins b (execute c a s) := by
  induction a generalizing s with
  | nil => simp [safeRun,execute]
  | cons l a ih => simp only [List.cons_append,safeRun,ih,execute,List.foldl_cons,and_assoc]

theorem Tape.correct (t : Tape σ np xs) (F : Frame c w) (one live : Fin d)
    (slot : Fin xs.length ↪ Fin d) (apart₁ : ∀ j, one ≠ slot j) (apart₂ : ∀ j, live ≠ slot j)
    (s : P → Vec d) (hc : ∀ i, s i one = 1) (hl : ∀ i, s i live = bit (CRASP.live (c.index i)))
    (seed : ∀ i j, s i (slot j) = (t.embed (c.token i) j : ℝ) + t.position (c.index i) j) :
    let ls := (t.layers one live slot).map ILayer.layer
    safeRun c margins ls s ∧
      (∀ i j, execute c ls s i (slot j) = xs.get j w (c.index i)) ∧
      ∀ i r, (∀ j, r ≠ slot j) → execute c ls s i r = s i r := by
  induction t with
  | nil => exact ⟨trivial,fun _ j => j.elim0,fun _ _ _ => rfl⟩
  | @push xs prev op ok ih =>
    let older : Fin xs.length ↪ Fin d := ⟨fun j => slot j.succ,fun _ _ h => Fin.succ_injective _ (slot.injective h)⟩
    let body := (prev.layers one live older).map ILayer.layer
    let mid := execute c body s
    obtain ⟨safe,values,keep⟩ := ih older (fun j => apart₁ j.succ) (fun j => apart₂ j.succ)
      (fun i j => seed i j.succ)
    have fresh (i) : mid i (slot (0 : Fin (xs.length+1))) = (op.embed (c.token i) : ℝ) + op.position (c.index i) :=
      (keep i _ (fun j eq => Fin.succ_ne_zero j (slot.injective eq.symm))).trans (seed i (0 : Fin (xs.length+1)))
    obtain ⟨next,eq⟩ := op.correct xs.get ok F one live (slot (0 : Fin (xs.length+1))) older mid
      (fun i => (keep i _ (fun j => apart₁ j.succ)).trans (hc i))
      (fun i => (keep i _ (fun j => apart₂ j.succ)).trans (hl i)) values fresh
    simp only [Tape.layers,List.map_append,safeRun_append,execute,List.foldl_append]
    refine ⟨⟨safe,next⟩,?_,?_⟩
    · intro i j
      refine Fin.cases ?_ (fun u => ?_) j
      · simpa only [if_pos rfl] using eq i (slot (0 : Fin (xs.length+1)))
      · have ne : slot u.succ ≠ slot (0 : Fin (xs.length+1)) := fun h => Fin.succ_ne_zero _ (slot.injective h)
        exact (by simpa only [if_neg ne] using eq i (slot u.succ) : _ = mid i (older u)) |>.trans (values i u)
    · intro i r away
      exact (by simpa only [if_neg (away (0 : Fin (xs.length+1)))] using eq i r : _ = mid i r) |>.trans
        (keep i r (fun j => away j.succ))

end
end Huang.CRASP
