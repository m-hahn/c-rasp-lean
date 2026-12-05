import Huang.ReplayColumns

namespace Huang.PeriodicLift
open Transformer Communication LagLift
noncomputable section

/-- Product data previously proved uniform for a bounded run. -/
structure Window {σ : Type} (T : Transformer σ) (D R k w : ℕ) where
  positive : 0 < D
  invariant : T.Invariant w
  periodic : T.ProductsPeriodicThrough D k w
  ordinary : ∀ h j, (T.atHead h).spec.position j = 0
  localRaw : ∀ h j, R ≤ j → j < w → T.raw h j = 0

variable {σ P : Type} {T : Transformer σ} {D R k w : ℕ} (W : Window T D R k w)
variable (c : Context σ P) (o : ℕ)

def before (i : P) := T.position (c.index i+o)
def phase (i : P) := T.position (c.index i%D)
def residue (i : P) := marker D (c.index i%D)
def after (i : P) : Vec (T.width+D) := Fin.append (phase (T:=T) (D:=D) c i) (residue (D:=D) c i)

variable {c o}
abbrev Correspond {I : Type} (ls : List (Layer T.width T.heads)) (A : I → Vec T.width) (B : I → Vec (T.width+D)) :=
  ∀ i, Column T D (before (T:=T) c o) (phase (T:=T) (D:=D) c) ls (A i) (B i)

theorem act_block {d} (a : AttentionHead d) (p : ℕ → Vec d) (D R : ℕ) (u v : Vec d) (x y : Vec D) :
    Replay.act (head p D R a) (Fin.append u x) (Fin.append v y) =
      Replay.act a u v + dot x ((cancel a p D).mulVec y) := by
  unfold Replay.act head
  rw [block_mul, block_mul, Matrix.one_mulVec, dot_append]

theorem act_left {d} (a : AttentionHead d) (p : ℕ → Vec d) (R : ℕ) (u v : Vec d) (x : Vec D) :
    Replay.act (head p D R a) (Fin.append u 0) (Fin.append v x) = Replay.act a u v := by
  simp [act_block, dot]

theorem act_right {d} (a : AttentionHead d) (p : ℕ → Vec d) (R : ℕ) (u v : Vec d) (x : Vec D) :
    Replay.act (head p D R a) (Fin.append u x) (Fin.append v 0) = Replay.act a u v := by
  simp [act_block, dot]

variable (hw : ∀ i, c.index i + o < w) (hk : ∀ i, c.index i < k)
variable (ls tail : List (Layer T.width T.heads)) (parts : ls++tail = T.layers)
include W hw hk parts

theorem dynamic_pair (h : T.HeadIndex) {u v u' v'}
    (hu : Column T D (before c o) (phase (D:=D) c) ls u u')
    (hv : Column T D (before c o) (phase (D:=D) c) ls v v') :
    Replay.act (T.atHead h) u v = Replay.act (head T.position D R (T.atHead h)) u' v' := by
  have path {S} (hs : S ∈ valuePaths ls) : S ∈ valuePaths T.layers := parts ▸ path_tail tail hs
  have used {S} (hs : S ∈ usedPaths ls) : S ∈ usedPaths T.layers := parts ▸ used_tail tail hs
  have small (i : P) := (Nat.mod_le (c.index i) D).trans_lt ((Nat.le_add_right ..).trans_lt (hw i))
  cases hu with
  | fixed a ha S hs =>
    cases hv with
    | fixed v hv U hu => rw [act_left]
    | pos i U hu =>
      rw [act_left]
      exact ((W.invariant.1 h S (path hs) U (used_path (used hu))).2 a ha _ _ (hw i) (small i)).1
  | pos i S hs =>
    cases hv with
    | fixed v hv U hu =>
      rw [act_left]
      exact ((W.invariant.1 h S (used_path (used hs)) U (path hu)).2 v hv _ _ (hw i) (small i)).2
    | pos j U hu =>
      rw [act_left]
      exact W.periodic h S U (used_path (used hs)) (used_path (used hu)) (Or.inl (used hs)) _ (hk i) _ (hk j) o (hw i) (hw j)

theorem plain_dynamic (h : T.HeadIndex) (i : P) {u u'}
    (cu : Column T D (before c o) (phase (D:=D) c) ls u u') :
    Replay.act (T.atHead h) (before c o i) u = Replay.act (head T.position D R (T.atHead h)) (after c i) u' ∧
    Replay.act (T.atHead h) u (before c o i) = Replay.act (head T.position D R (T.atHead h)) u' (after c i) := by
  have path {S} (hs : S ∈ valuePaths ls) : S ∈ valuePaths T.layers := parts ▸ path_tail tail hs
  have used {S} (hs : S ∈ usedPaths ls) : S ∈ usedPaths T.layers := parts ▸ used_tail tail hs
  have small := (Nat.mod_le (c.index i) D).trans_lt ((Nat.le_add_right ..).trans_lt (hw i))
  cases cu with
  | fixed a ha S hs =>
    simp only [after, act_right, act_left]
    have l := ((W.invariant.1 h 1 (one_path _) S (path hs)).2 a ha _ _ (hw i) small).2
    have r := ((W.invariant.1 h S (path hs) 1 (one_path _)).2 a ha _ _ (hw i) small).1
    simpa only [alpha, Matrix.one_mulVec] using And.intro l r
  | pos j S hs =>
    simp only [after, act_right, act_left]
    have l := W.periodic h 1 S (one_path _) (used_path (used hs)) (Or.inr (used hs)) _ (hk i) _ (hk j) o (hw i) (hw j)
    have r := W.periodic h S 1 (used_path (used hs)) (one_path _) (Or.inl (used hs)) _ (hk j) _ (hk i) o (hw j) (hw i)
    simpa only [alpha, Matrix.one_mulVec] using And.intro l r

omit hk parts in
theorem plain_pair (h : T.HeadIndex) (i j : P) (le : c.index j ≤ c.index i) :
    Replay.act (T.atHead h) (before c o j) (before c o i) + (T.atHead h).spec.position (c.index i-c.index j) =
    Replay.act (head T.position D R (T.atHead h)) (after c j) (after c i) +
      (head T.position D R (T.atHead h)).spec.position (c.index i-c.index j) := by
  let lag := c.index i-c.index j
  have hj := hw j
  have hi := hw i
  have shift := (W.invariant.1 h 1 (one_path _) 1 (one_path _)).1 0 lag (c.index j+o) (by omega) (by dsimp [lag]; omega)
  simp only [alpha, Matrix.one_mulVec, Nat.zero_add] at shift
  have eq : lag+(c.index j+o) = c.index i+o := by dsimp [lag]; omega
  rw [eq] at shift
  rw [W.ordinary, add_zero, show Replay.act (head T.position D R (T.atHead h)) (after c j) (after c i) = 0 from
    cancel_pair W.positive T.position (T.atHead h) (c.index j) (c.index i), zero_add]
  change Replay.act _ _ _ = if lag < R then T.raw h lag else 0
  have rawEq : Replay.act (T.atHead h) (before c o j) (before c o i) = T.raw h lag := shift.symm
  split
  · exact rawEq
  · exact rawEq.trans (W.localRaw h lag (by omega) (by dsimp [lag]; omega))

omit hk in
theorem read_column (row : Vec T.width) (hr : T.readRow row) {u u'}
    (cu : Column T D (before c o) (phase (D:=D) c) ls u u') :
    dot row u = dot (Fin.append row 0) u' := by
  cases cu with
  | fixed v hv S hS => rw [dot_append]; simp [dot]
  | pos i S hS =>
    rw [dot_append]
    simp only [dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact W.invariant.2 S (parts ▸ path_tail tail (used_path hS)) row hr _ _ (hw i)
      ((Nat.mod_le ..).trans_lt ((Nat.le_add_right ..).trans_lt (hw i)))

omit hk parts in
theorem read_plain (row : Vec T.width) (hr : T.readRow row) (i : P) :
    dot row (before c o i) = dot (Fin.append row 0) (after (T:=T) (D:=D) c i) := by
  rw [after,dot_append]
  simp only [dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have eq := W.invariant.2 1 (one_path _) row hr _ _ (hw i)
      ((Nat.mod_le (c.index i) D).trans_lt ((Nat.le_add_right ..).trans_lt (hw i)))
  simpa only [Matrix.one_mulVec] using eq

end
end Huang.PeriodicLift
