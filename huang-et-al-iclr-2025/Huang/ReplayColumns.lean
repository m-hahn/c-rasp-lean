import Huang.PeriodicLift
import Huang.ProductPeriod

namespace Huang.Transformer
variable {d H : ℕ}

theorem one_path (ls : List (Layer d H)) : (1 : Mat d d) ∈ valuePaths ls := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => exact Or.inl ih

theorem used_path {ls : List (Layer d H)} {s} (h : s ∈ usedPaths ls) : s ∈ valuePaths ls := by
  induction ls generalizing s with
  | nil => exact False.elim h
  | cons _ _ ih => exact h.elim (fun h => Or.inl (ih h)) Or.inr

theorem path_tail {ls : List (Layer d H)} (tail : List (Layer d H)) {s} (h : s ∈ valuePaths ls) :
    s ∈ valuePaths (ls++tail) := by
  induction ls generalizing s with
  | nil => obtain rfl : s = 1 := h; exact one_path _
  | cons _ ls ih =>
    rcases h with h | ⟨u,hu,a,rfl⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨u,ih hu,a,rfl⟩

theorem used_tail {ls : List (Layer d H)} (tail : List (Layer d H)) {s} (h : s ∈ usedPaths ls) :
    s ∈ usedPaths (ls++tail) := by
  induction ls generalizing s with
  | nil => exact False.elim h
  | cons _ ls ih =>
    rcases h with h | ⟨u,hu,a,rfl⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨u,path_tail tail hu,a,rfl⟩

theorem append_value {ls : List (Layer d H)} (L : Layer d H) (a : Fin H) {s} (h : s ∈ valuePaths ls) :
    (L.heads a).value*s ∈ usedPaths (ls++[L]) := by
  induction ls generalizing s with
  | nil =>
    obtain rfl : s = 1 := h
    exact Or.inr ⟨1,rfl,a,by simp⟩
  | cons M ls ih =>
    rcases h with h | ⟨u,hu,b,rfl⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨(L.heads a).value*u,used_path (ih hu),b,(Matrix.mul_assoc ..).symm⟩

end Huang.Transformer

namespace Huang.PeriodicLift
open Transformer Communication LagLift
noncomputable section

variable {σ P : Type} (T : Transformer σ) (D : ℕ) (p q : P → Vec T.width)

/-- A column which has passed through at least one value matrix can depend on
residues. Token and MLP columns are copied identically in the main coordinates. -/
inductive Column (ls : List (Layer T.width T.heads)) : Vec T.width → Vec (T.width+D) → Prop
  | fixed (v : Vec T.width) (hv : T.source v) (s : Mat T.width T.width) (hs : s ∈ valuePaths ls) :
      Column ls (s.mulVec v) (Fin.append (s.mulVec v) 0)
  | pos (i : P) (s : Mat T.width T.width) (hs : s ∈ usedPaths ls) :
      Column ls (s.mulVec (p i)) (Fin.append (s.mulVec (q i)) 0)

variable {T D p q} {ls : List (Layer T.width T.heads)}
variable {u : Vec T.width} {u' : Vec (T.width+D)}

theorem Column.carry (h : Column T D p q ls u u') (L : Layer T.width T.heads) :
    Column T D p q (ls++[L]) u u' := by
  cases h with
  | fixed v hv s hs => exact .fixed v hv s (path_tail _ hs)
  | pos i s hs => exact .pos i s (used_tail _ hs)

theorem Column.value (h : Column T D p q ls u u') (L : Layer T.width T.heads) (a : Fin T.heads) :
    Column T D p q (ls++[L]) ((L.heads a).value.mulVec u) ((block (L.heads a).value (0 : Mat D D)).mulVec u') := by
  cases h with
  | fixed v hv s hs =>
    simpa only [block_mul, Matrix.mulVec_zero, Matrix.mulVec_mulVec] using
      (show Column T D p q _ _ _ from .fixed v hv _ (used_path (append_value L a hs)))
  | pos i s hs =>
    simpa only [block_mul, Matrix.mulVec_zero, Matrix.mulVec_mulVec] using
      (show Column T D p q _ _ _ from .pos i _ (append_value L a (used_path hs)))

theorem Column.first (v : Vec T.width) (hv : T.source v) :
    Column T D p q ls v (Fin.append v 0) := by
  simpa only [Matrix.one_mulVec] using (show Column T D p q ls _ _ from .fixed v hv 1 (one_path ls))

variable {I : Type} (L : Layer T.width T.heads) (R : ℕ) (aux : P → Vec D)
    {A : I → Vec T.width} {B : I → Vec (T.width+D)}

theorem att_columns (cols : ∀ i, Column T D p q ls (A i) (B i)) :
    ∀ a, Column T D p q (ls++[L]) (Replay.attDict L p A a)
      (Replay.attDict (layer T.position D R L) (fun i => Fin.append (q i) (aux i)) B a) := by
  rintro (a|⟨h,i|a⟩)
  · exact (cols a).carry L
  · have hs := append_value (ls:=ls) L h (one_path ls)
    change Column _ _ _ _ _ ((L.heads h).value.mulVec (p i)) ((block _ (0 : Mat D D)).mulVec (Fin.append _ _))
    rw [block_mul, Matrix.zero_mulVec]
    simpa only [Matrix.mul_one] using (show Column T D p q _ _ _ from .pos i _ hs)
  · exact (cols a).value L h

theorem next_columns (l : T.LayerIndex) (eq : T.layers.get l = L)
    (cols : ∀ i, Column T D p q ls (A i) (B i)) :
    ∀ a, Column T D p q (ls++[L]) (Replay.nextDict L p A a)
      (Replay.nextDict (layer T.position D R L) (fun i => Fin.append (q i) (aux i)) B a) := by
  subst L
  rintro (a|j)
  · exact att_columns _ R aux cols a
  · let v : Vec T.width := fun i => (T.layers.get l).B i j
    have eq : (fun i => (layer T.position D R (T.layers.get l)).B i j) = Fin.append v 0 := by
      funext i
      induction i using Fin.addCases <;> simp [layer, LagLift.layer, padCols,v]
    change Column _ _ _ _ _ v (fun i => (layer T.position D R (T.layers.get l)).B i j)
    rw [eq]
    exact Column.first v (Or.inr ⟨l,j,fun _ => rfl⟩)

end
end Huang.PeriodicLift
