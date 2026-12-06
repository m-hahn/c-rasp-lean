import Yang.Graph

set_option linter.unusedSectionVars false

namespace Yang
variable {Q A : Type} [Fintype Q] [LinearOrder Q] [Fintype A] [LinearOrder A]
variable (δ : Q → A → Q) (W : Finset Q)

abbrev Pairs (Q : Type) := Finset (Q × Q)

def enum (X : Type) [Fintype X] [LinearOrder X] := Finset.univ.sort (α := X) (· ≤ ·)

@[simp] theorem mem_enum {X : Type} [Fintype X] [LinearOrder X] (x : X) : x ∈ enum X := by
  simp [enum]

/-- Sources still indistinguishable by earlier counters must use the same increment
on the same letter, whenever both transitions stay in the component. -/
def Compatible (s : Pairs Q) (V : Vec Q) : Prop :=
  ∀ p ∈ W, ∀ q ∈ W, (p, q) ∉ s → ∀ a, δ p a ∈ W → δ q a ∈ W →
    V (δ p a) - V p = V (δ q a) - V q

def rows (s : Pairs Q) : List (Row Q) :=
  (enum Q).flatMap fun p => (enum Q).flatMap fun q => (enum A).map fun a =>
    if p ∈ W ∧ q ∈ W ∧ (p, q) ∉ s ∧ δ p a ∈ W ∧ δ q a ∈ W then
      (coord (δ p a) - coord p) - (coord (δ q a) - coord q)
    else 0

theorem rows_spec (s : Pairs Q) (V : Vec Q) :
    (∀ row ∈ rows δ W s, row V = 0) ↔ Compatible δ W s V := by
  simp only [rows, List.mem_flatMap, List.mem_map, mem_enum, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h p hp q hq hpq a ha hb
    have := h _ p q a rfl
    simpa [hp, hq, hpq, ha, hb, coord, sub_eq_zero] using this
  · rintro h _ p q a rfl
    split_ifs with hc
    · exact sub_eq_zero.mpr (h p hc.1 q hc.2.1 hc.2.2.1 a hc.2.2.2.1 hc.2.2.2.2)
    · rfl

def refine (s : Pairs Q) : Pairs Q :=
  let kernel := eliminate (rows δ W s)
  let column := tabulate (fun i => tabulate (kernel (unitVec i)))
  s ∪ Finset.univ.filter (fun pq => ∃ i : Q, (column.get i).get pq.1 ≠ (column.get i).get pq.2)

private theorem refine_eq (s : Pairs Q) :
    refine δ W s = s ∪ Finset.univ.filter (fun pq => separates (rows δ W s) pq.1 pq.2) := by
  simp [refine, separates]

def distinguished := close (refine δ W) (fun _ => Finset.subset_union_left) ∅

theorem mem_refine (s : Pairs Q) (p q : Q) :
    (p, q) ∈ refine δ W s ↔ (p, q) ∈ s ∨ ∃ V, Compatible δ W s V ∧ V p ≠ V q := by
  simp [refine_eq, separates_iff, rows_spec]

theorem fixed_compatible {V : Vec Q} (h : Compatible δ W (distinguished δ W) V)
    {p q : Q} (hpq : (p, q) ∉ distinguished δ W) : V p = V q := by
  have H := (close_spec (step := refine δ W) (fun _ => Finset.subset_union_left)
    ∅ (P := fun _ => True) trivial (by simp)).2
  by_contra hn
  apply hpq
  unfold distinguished
  rw [← H]
  exact (mem_refine ..).2 (.inr ⟨V, h, hn⟩)

def signature (s : Pairs Q) (p : Q) := fun q => decide ((p, q) ∈ s)

/-- A finite family of C-RASP tests computes the current partition on every internal path. -/
def Tracked (root : Q) (s : Pairs Q) := ∃ f : List A → Q → Bool, Program A f ∧
  ∀ w, Inside δ W root w → f w = signature s (walk δ root w)

private theorem tracked_next (root : Q) (s : Pairs Q) (diag : ∀ q, (q, q) ∉ s)
    (ht : Tracked δ W root s) : Tracked δ W root (refine δ W s) := by
  classical
  obtain ⟨f, pf, hf⟩ := ht
  let V (i : Q) := eliminate (rows δ W s) (unitVec i)
  have hv (i : Q) : Compatible δ W s (V i) :=
    (rows_spec ..).1 ((eliminate_spec _).1 _)
  let src (b : Q → Bool) (a : A) (q : Q) := q ∈ W ∧ signature s q = b ∧ δ q a ∈ W
  let wt (i : Q) (b : Q → Bool) (a : A) : ℤ :=
    if h : ∃ q, src b a q then
      V i (δ h.choose a) - V i h.choose
    else 0
  have increment (i q : Q) (a : A) (hq : q ∈ W) (ha : δ q a ∈ W) :
      wt i (signature s q) a = V i (δ q a) - V i q := by
    have h : ∃ z, src (signature s q) a z := ⟨q, hq, rfl, ha⟩
    rw [show wt i (signature s q) a = _ from dif_pos h]
    obtain ⟨hz, he, ha'⟩ := h.choose_spec
    have eq := congrFun he q
    have hpair : (h.choose, q) ∉ s := by simpa [signature, diag] using eq
    exact hv i _ hz _ hq hpair a ha' ha
  have count (i : Q) (w : List A) (hw : Inside δ W root w) :
      total f (wt i) w = V i (walk δ root w) - V i root := by
    induction w with
    | nil => simp [total, walk]
    | cons a w ih =>
      rw [total, ih hw.1, hf w hw.1, increment i _ a (Inside.last δ hw.1) hw.2, walk]
      omega
  let tests (iq : Q × Q) := fun w => decide (total f (wt iq.1) w = V iq.1 iq.2 - V iq.1 root)
  have pt : Program A (fun w iq => tests iq w) :=
    Program.table false (fun iq => pf.equals (wt iq.1) _)
  let read (b : Q → Bool) (t : Q × Q → Bool) := fun q => b q || decide (∃ i, t (i, q) = false)
  refine ⟨_, pf.combine pt read, ?_⟩
  intro w hw
  funext q
  simp only [read, tests, count _ w hw, hf w hw, signature, refine_eq, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and, separates, decide_eq_true_eq,
    decide_eq_false_iff_not, sub_left_inj, V]
  apply Bool.eq_iff_iff.mpr
  simp

theorem tracked_distinguished (root : Q) : Tracked δ W root (distinguished δ W) := by
  refine ((close_spec (step := refine δ W) (fun _ => Finset.subset_union_left)
    ∅ (P := fun s => (∀ q, (q, q) ∉ s) ∧ Tracked δ W root s) ?_ ?_).1).2
  · exact ⟨by simp, _, Program.const (fun _ => false), by intros; funext; simp [signature]⟩
  · rintro s ⟨hd, hs⟩
    exact ⟨by simp [mem_refine, hd], tracked_next δ W root s hd hs⟩

def componentOK (root : Q) : Bool :=
  let W := component δ root
  let s := distinguished δ W
  decide (∀ p ∈ W, ∀ q ∈ W, p ≠ q → (p, q) ∈ s)

theorem local_tracker (root : Q) (ok : componentOK δ root = true) :
    ∃ f : List A → Q, Program A f ∧ ∀ w, Inside δ (component δ root) root w →
      f w = walk δ root w := by
  classical
  let W := component δ root
  let s := distinguished δ W
  obtain ⟨f, pf, hf⟩ := tracked_distinguished δ W root
  have diag : ∀ q, (q, q) ∉ s := (close_spec (step := refine δ W)
    (fun _ => Finset.subset_union_left) ∅ (P := fun t => ∀ q, (q, q) ∉ t) (by simp)
    (by intro t h; simp [mem_refine, h])).1
  let decode (b : Q → Bool) := if h : ∃ q ∈ W, b q = false then h.choose else root
  refine ⟨_, pf.map decode, ?_⟩
  intro w hw
  rw [hf w hw]
  let q := walk δ root w
  have h : ∃ r ∈ W, signature s q r = false := ⟨q, Inside.last δ hw, by simp [signature, diag]⟩
  change decode (signature s q) = q
  rw [show decode (signature s q) = _ from dif_pos h]
  by_contra hn
  have ho : ∀ p ∈ W, ∀ r ∈ W, p ≠ r → (p, r) ∈ s := of_decide_eq_true ok
  have := ho q (Inside.last δ hw) _ h.choose_spec.1 (Ne.symm hn)
  exact (of_decide_eq_false h.choose_spec.2) this

end Yang
