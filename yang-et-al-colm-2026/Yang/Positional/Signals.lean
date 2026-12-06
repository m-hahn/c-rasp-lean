import Yang.Program
import Mathlib.Data.Fintype.BigOperators

/-! Finite observations of a prefix counter program. The output type can be infinite
(e.g. a bounded integer correction), but the representation is always finite. -/
namespace Yang.Positional
variable {A B C D : Type}

structure View (A B : Type) where
  State : Type
  [finite : Fintype State]
  signal : List A → State
  program : Program A signal
  read : State → B

attribute [instance] View.finite

def Plain (f : List A → B) := ∃ v : View A B, ∀ w, v.read (v.signal w) = f w

namespace Plain

theorem of_program [Fintype B] {f : List A → B} (p : Program A f) : Plain f :=
  ⟨⟨B, f, p, id⟩, fun _ => rfl⟩

theorem program [Fintype B] {f : List A → B} (p : Plain f) : Program A f := by
  obtain ⟨v, h⟩ := p
  exact (v.program.map v.read).congr h

theorem const (b : B) : Plain (fun _ : List A => b) :=
  ⟨⟨Unit, fun _ => (), .const (), fun _ => b⟩, fun _ => rfl⟩

theorem congr {f g : List A → B} (p : Plain f) (h : ∀ w, f w = g w) : Plain g := funext h ▸ p

theorem map {f : List A → B} (p : Plain f) (g : B → C) : Plain (fun w => g (f w)) := by
  obtain ⟨v, h⟩ := p
  exact ⟨{v with read := g ∘ v.read}, fun w => congrArg g (h w)⟩

theorem combine {f : List A → B} {g : List A → C} (p : Plain f) (q : Plain g) (op : B → C → D) :
    Plain (fun w => op (f w) (g w)) := by
  obtain ⟨u, hu⟩ := p
  obtain ⟨v, hv⟩ := q
  exact ⟨⟨_, _, u.program.pair v.program, fun x => op (u.read x.1) (v.read x.2)⟩,
    fun w => congrArg₂ op (hu w) (hv w)⟩

theorem table {I : Type} [Fintype I] (b : B) {f : I → List A → B} (p : ∀ i, Plain (f i)) :
    Plain (fun w i => f i w) := by
  classical
  have H (s : Finset I) : Plain (fun w i => if i ∈ s then f i w else b) := by
    induction s using Finset.induction_on with
    | empty => simpa using (const (A := A) (fun _ : I => b))
    | @insert i s hi ih =>
      apply (ih.combine (p i) (fun t x j => if j = i then x else t j)).congr
      intro w
      funext j
      by_cases h : j = i <;> simp [h]
  simpa using H Finset.univ

theorem total_congr {f : List A → B} {g : List A → C} {u : B → A → ℤ} {v : C → A → ℤ}
    (eq : ∀ w a, u (f w) a = v (g w) a) (w : List A) : total f u w = total g v w := by
  induction w <;> simp [total, eq, *]

/-- Compare an unbounded total with a bounded, observable cutoff. -/
theorem threshold {f : List A → B} {k : List A → ℤ} (p : Plain f) (q : Plain k)
    (wt : B → A → ℤ) : Plain (fun w => decide (k w ≤ total f wt w)) := by
  classical
  obtain ⟨v, h⟩ := p
  obtain ⟨c, j⟩ := q
  let tests (i : c.State) := v.program.test (fun b => wt (v.read b)) (c.read i)
  apply of_program
  apply (c.program.combine (Program.table false tests) (fun i t => t i)).congr
  intro w
  simp only [j, total_congr (f := v.signal) (g := f) (u := fun b => wt (v.read b))
    (v := wt) (fun w a => congrArg (fun x => wt x a) (h w))]

theorem future {f : List A → B} (p : Plain f) (v : List A) : Plain (fun w => f (v ++ w)) := by
  obtain ⟨c, h⟩ := p
  exact ((of_program (c.program.future v)).map c.read).congr (fun w => h _)

end Plain

/-- Cost incurred on a fixed continuation; words in this module are newest first. -/
def extra (f : List A → B) (wt : B → A → ℤ) (w : List A) : List A → ℤ
  | [] => 0
  | a :: v => extra f wt w v + wt (f (v ++ w)) a

theorem total_append (f : List A → B) (wt : B → A → ℤ) (v w : List A) :
    total f wt (v ++ w) = total f wt w + extra f wt w v := by
  induction v with
  | nil => simp [extra]
  | cons a v ih => simp only [List.cons_append, total, extra, ih, add_assoc]

/-- Inverse images of ordinary programs under word morphisms, including erasure.
The stronger induction statement supplies every intermediate offset in a block. -/
private theorem program_blocks [Fintype A] {sig : List C → B} (pg : Program C sig) (h : A → List C) :
    ∀ v, Plain (fun w => sig (v ++ w.flatMap h)) := by
  classical
  induction pg with
  | const x => exact fun _ => .const x
  | @extend X Y _ _ g prev wt cut emit ih =>
    have ex (v : List C) : Plain (fun w : List A => extra g wt (w.flatMap h) v) := by
      induction v with
      | nil => exact .const 0
      | cons a v hv => exact hv.combine (ih v) (fun n b => n + wt b a)
    let delta (w : List A) (a : A) := extra g wt (w.flatMap h) (h a)
    have pd : Plain delta := Plain.table 0 (fun a => ex (h a))
    have sum (w : List A) : total delta (fun t a => t a) w = total g wt (w.flatMap h) := by
      induction w with
      | nil => rfl
      | cons a w hw => simp [total, hw, total_append, delta]
    intro v
    apply ((ih v).combine (pd.threshold ((ex v).map (fun n => cut-n)) (fun t a => t a)) emit).congr
    intro w
    simp only [sum, total_append, sub_le_iff_le_add]

theorem plain_flatMap [Fintype A] {f : List C → B} (p : Plain f) (h : A → List C) :
    Plain (fun w => f (w.flatMap h)) := by
  obtain ⟨rep, hr⟩ := p
  exact ((program_blocks rep.program h []).map rep.read).congr (fun w => hr _)

end Yang.Positional
