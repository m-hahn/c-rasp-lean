import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Ring.Int

/-! Strict prefix-counting C-RASP with an end-of-string readout (Appendices E and J).
Internally words are stored newest letter first, so that one clock tick is list cons.
The public language interface uses ordinary left-to-right words. -/

namespace CRASP.Ordinary

variable {A B C D : Type}

/-- Integrate a weight chosen from the past output and the current letter. -/
def total (f : List A → B) (weight : B → A → ℤ) : List A → ℤ
  | [] => 0
  | a :: w => total f weight w + weight (f w) a

/-- A straight-line program. Each instruction thresholds an integer linear combination
of strict prefix counts. Its finite output table can retain all earlier Boolean tests.
A weight table is the linear combination of the indicators of its input cells. -/
inductive Program (A : Type) : {B : Type} → (List A → B) → Prop
  | const {B : Type} [Fintype B] (b : B) : Program A (fun _ => b)
  | extend {B C : Type} [Fintype B] [Fintype C] {f : List A → B} (prev : Program A f)
      (weight : B → A → ℤ) (cut : ℤ) (emit : B → Bool → C) :
      Program A (fun w => emit (f w) (decide (cut ≤ total f weight w)))

namespace Program

theorem map [Fintype B] [Fintype C] {f : List A → B} (p : Program A f) (g : B → C) :
    Program A (fun w => g (f w)) :=
  p.extend (fun _ _ => 0) 0 (fun b _ => g b)

theorem congr {f g : List A → B} (p : Program A f) (h : ∀ w, f w = g w) : Program A g :=
  funext h ▸ p

theorem pair [Fintype B] {f : List A → B} (p : Program A f)
    {g : List A → C} (q : Program A g) [Fintype C] :
    Program A (fun w => (f w, g w)) := by
  induction q with
  | const c => exact p.map (fun b => (b, c))
  | @extend X Y _ _ g prev weight cut emit ih =>
    have h := ih
    apply (h.extend (fun x a => weight x.2 a) cut (fun x t => (x.1, emit x.2 t))).congr
    intro w
    have H : total (fun v => (f v, g v)) (fun x a => weight x.2 a) w = total g weight w := by
      induction w with
      | nil => rfl
      | cons a w ih => simp only [total, ih]
    simp only [H]

theorem combine [Fintype B] [Fintype C] [Fintype D] {f : List A → B} {g : List A → C}
    (p : Program A f) (q : Program A g) (op : B → C → D) :
    Program A (fun w => op (f w) (g w)) := (p.pair q).map (fun x => op x.1 x.2)

theorem test [Fintype B] {f : List A → B} (p : Program A f)
    (weight : B → A → ℤ) (cut : ℤ) :
    Program A (fun w => decide (cut ≤ total f weight w)) :=
  p.extend weight cut (fun _ t => t)

theorem equals [Fintype B] {f : List A → B} (p : Program A f)
    (weight : B → A → ℤ) (k : ℤ) :
    Program A (fun w => decide (total f weight w = k)) := by
  apply ((p.test weight k).combine (p.test weight (k+1)) (fun x y => x && !y)).congr
  intro w
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- Assemble a finite family of independent signals into one output table. -/
theorem table {I : Type} [Fintype I] [DecidableEq I] [Fintype B]
    (defaultValue : B) {f : I → List A → B} (p : ∀ i, Program A (f i)) :
    Program A (fun w i => f i w) := by
  classical
  have aux (s : Finset I) : Program A (fun w i => if i ∈ s then f i w else defaultValue) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Program.const (A := A) (fun _ : I => defaultValue))
    | @insert i s hi ih =>
      apply (ih.combine (p i) (fun t b j => if j = i then b else t j)).congr
      intro w
      funext j
      by_cases h : j = i <;> simp [h]
  simpa using aux Finset.univ

/-- Read one fixed future letter, using a finite family of shifted thresholds. -/
theorem next [Fintype B] {f : List A → B} (p : Program A f) (a : A) :
    Program A (fun w => f (a :: w)) := by
  classical
  induction p with
  | const b => exact .const b
  | @extend X Y _ _ g prev weight cut emit ih =>
    let tests (x : X) := fun w => decide (cut - weight x a ≤ total g weight w)
    have pt : Program A (fun w x => tests x w) :=
      table false (fun x => prev.test weight (cut - weight x a))
    have obs := (prev.pair (ih)).pair pt
    apply (obs.map (fun x => emit x.1.2 (x.2 x.1.1))).congr
    intro w
    simp [tests, total, sub_le_iff_le_add]

theorem future [Fintype B] {f : List A → B} (p : Program A f) (v : List A) :
    Program A (fun w => f (v ++ w)) := by
  induction v generalizing f with
  | nil => exact p
  | cons a v ih => exact ih (p.next a)

/-- Filter a stream by a previously computed signal. -/
def select (f : List A → B) (keep : B → A → Bool) : List A → List A
  | [] => []
  | a :: w => if keep (f w) a then a :: select f keep w else select f keep w

theorem filter [Fintype B] {f : List A → B} (p : Program A f) (keep : B → A → Bool)
    {g : List A → C} (q : Program A g) [Fintype C] : Program A (fun w => g (select f keep w)) := by
  induction q with
  | const c => exact .const c
  | @extend X Y _ _ g prev weight cut emit ih =>
    let wt (x : B × X) (a : A) := if keep x.1 a then weight x.2 a else 0
    have old := ih
    apply ((p.pair old).extend wt cut (fun x b => emit x.2 b)).congr
    intro w
    have H : total (fun v => (f v, g (select f keep v))) wt w =
        total g weight (select f keep w) := by
      induction w with
      | nil => rfl
      | cons a w ih => by_cases h : keep (f w) a <;> simp [select, total, ih, wt, h]
    simp only [H]

variable {Q : Type}

def ever (f : List A → B) (event : B → A → Bool) : List A → Bool
  | [] => false
  | a :: w => ever f event w || event (f w) a

theorem ever_definable [Fintype B] {f : List A → B} (p : Program A f)
    (event : B → A → Bool) : Program A (ever f event) := by
  let wt (b : B) (a : A) : ℤ := if event b a then 1 else 0
  apply (p.test wt 1).congr
  intro w
  have H (v : List A) : 0 ≤ total f wt v := by
    induction v with
    | nil => rfl
    | cons a v ih =>
      change 0 ≤ total f wt v + (if event (f v) a then 1 else 0)
      split <;> omega
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases h : event (f w) a <;> simp [ever, total, wt, h, ← ih, H]

/-- Latch the label of the first event. Subsequent events cannot change its value. -/
def firstEvent (f : List A → B) (event : B → A → Option Q) : List A → Option Q
  | [] => none
  | a :: w => (firstEvent f event w).or (event (f w) a)

theorem first_definable [Fintype B] [Fintype Q] [DecidableEq Q] {f : List A → B}
    (p : Program A f) (event : B → A → Option Q) : Program A (firstEvent f event) := by
  classical
  let seen := ever f (fun b a => (event b a).isSome)
  have ps : Program A seen := p.ever_definable _
  have hs (w : List A) : seen w = (firstEvent f event w).isSome := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      change (seen w || _) = _
      rw [ih, firstEvent]
      cases firstEvent f event w <;> simp
  let isFirst (q : Q) (b : B × Bool) (a : A) :=
    !b.2 && decide (event b.1 a = some q)
  let hit (q : Q) := ever (fun w => (f w, seen w)) (isFirst q)
  have ph (q : Q) : Program A (hit q) := (p.pair ps).ever_definable _
  have hh (q : Q) (w : List A) : hit q w = decide (firstEvent f event w = some q) := by
    induction w with
    | nil => simp [hit, ever, firstEvent]
    | cons a w ih =>
      change (hit q w || isFirst q (f w, seen w) a) = _
      rw [ih, hs, firstEvent]
      cases firstEvent f event w <;> simp [isFirst]
  let decode (t : Q → Bool) := if h : ∃ q, t q = true then some h.choose else none
  apply ((Program.table false ph).map decode).congr
  intro w
  dsimp only [decode]
  split_ifs with h
  · have := h.choose_spec
    rw [hh, decide_eq_true_eq] at this
    exact this.symm
  · cases e : firstEvent f event w with
    | none => rfl
    | some q => exact (h ⟨q, by simp [hh, e]⟩).elim

end Program

end CRASP.Ordinary
