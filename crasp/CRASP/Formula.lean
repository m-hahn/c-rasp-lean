import CRASP.Counter
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Choose

/-! The inclusive-count formula grammar from Appendix E. The current position
can be a letter or the end marker. The threshold includes the current position,
also when that position is the end marker. -/

set_option linter.unusedSectionVars false

namespace CRASP.Ordinary

inductive Formula (A : Type) : Type 1
  | atom (a : A)
  | neg (φ : Formula A)
  | conj (φ ψ : Formula A)
  | threshold (I : Type) [Fintype I] (weight : I → ℤ) (test : I → Formula A) (cut : ℤ)

namespace Formula
variable {A : Type} [DecidableEq A]

def weightSum {I : Type} [Fintype I] (weight : I → ℤ) (bits : I → Bool) : ℤ :=
  ∑ i, if bits i then weight i else 0

def eval : Formula A → List A → Option A → Bool
  | .atom a, _, t => decide (t = some a)
  | .neg φ, w, t => !(φ.eval w t)
  | .conj φ ψ, w, t => φ.eval w t && ψ.eval w t
  | @Formula.threshold _ I inst weight test cut, w, t =>
    letI := inst
    let value (v : List A) (x : Option A) := weightSum (I := I) weight (fun i => (test i).eval v x)
    decide (cut ≤ total id (fun v a => value v (some a)) w + value w t)

/-- Evaluate at EOS after an ordinary left-to-right word, including the empty word. -/
def accepts (φ : Formula A) (w : List A) : Bool := φ.eval w.reverse none

private theorem total_ext {B C : Type} {f : List A → B} {g : List A → C}
    {wt : B → A → ℤ} {wt' : C → A → ℤ} (h : ∀ w a, wt (f w) a = wt' (g w) a) (w : List A) :
    total f wt w = total g wt' w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [total, ih, h]

/-- Every formula at a specified current token is a finite cascade of strict-prefix
counters. The possible contributions of that token give finitely many shifted cuts. -/
theorem program [Fintype A] (φ : Formula A) (t : Option A) :
    Program A (fun w => φ.eval w t) := by
  classical
  induction φ generalizing t with
  | atom a => exact .const _
  | neg φ ih => exact (ih t).map (!·)
  | conj φ ψ ih jh => exact (ih t).combine (jh t) (· && ·)
  | threshold I weight test cut ih =>
    let signals (w : List A) (i : I × Option A) := (test i.1).eval w i.2
    have ps : Program A signals := Program.table false (fun i => ih i.1 i.2)
    let add (b : I × Option A → Bool) (x : Option A) := weightSum weight (fun i => b (i, x))
    let wt (b : I × Option A → Bool) (a : A) := add b (some a)
    let shifted (bits : I → Bool) (w : List A) := decide (cut - weightSum weight bits ≤ total signals wt w)
    have pt : Program A (fun w bits => shifted bits w) :=
      Program.table false (fun bits => ps.test wt (cut - weightSum weight bits))
    apply (ps.combine pt (fun b tests => tests (fun i => b (i, t)))).congr
    intro w
    have hh := total_ext (f := signals) (wt := wt) (g := id)
      (wt' := fun v a => weightSum weight (fun i => (test i).eval v (some a))) (fun _ _ => rfl) w
    simp only [shifted, hh, signals, eval, sub_le_iff_le_add]

private def Expressible (P : List A → Option A → Prop) :=
  ∃ φ : Formula A, ∀ w t, φ.eval w t = true ↔ P w t

private theorem ex_const (p : Prop) : Expressible (A := A) (fun _ _ => p) := by
  classical
  let f (k : ℤ) : Formula A := .threshold Empty Empty.elim Empty.elim k
  have zeroPast (w : List A) : total (id : List A → List A) (fun _ _ => (0 : ℤ)) w = 0 := by
    induction w <;> simp [total, *]
  by_cases h : p
  · exact ⟨f 0, by simp [f, eval, weightSum, zeroPast, h]⟩
  · exact ⟨f 1, by simp [f, eval, weightSum, zeroPast, h]⟩

private theorem ex_neg {P : List A → Option A → Prop} (hp : Expressible P) :
    Expressible (fun w t => ¬ P w t) := by
  obtain ⟨φ, h⟩ := hp
  exact ⟨.neg φ, by simp [eval, ← h]⟩

private theorem ex_and {P R : List A → Option A → Prop} (hp : Expressible P) (hr : Expressible R) :
    Expressible (fun w t => P w t ∧ R w t) := by
  obtain ⟨φ, h⟩ := hp
  obtain ⟨ψ, j⟩ := hr
  exact ⟨.conj φ ψ, by simp [eval, h, j]⟩

private theorem ex_or {P R : List A → Option A → Prop} (hp : Expressible P) (hr : Expressible R) :
    Expressible (fun w t => P w t ∨ R w t) := by
  classical
  simpa only [not_and_or, not_not] using ex_neg (ex_and (ex_neg hp) (ex_neg hr))

private theorem ex_finite {I : Type} [Fintype I] {P : I → List A → Option A → Prop}
    (h : ∀ i, Expressible (P i)) : Expressible (fun w t => ∃ i, P i w t) := by
  classical
  have H (s : Finset I) : Expressible (fun w t => ∃ i ∈ s, P i w t) := by
    induction s using Finset.induction_on with
    | empty => simpa using (ex_const (A := A) False)
    | @insert i s hi ih => simpa only [Finset.exists_mem_insert] using ex_or (h i) ih
  simpa using H Finset.univ

private theorem ex_token [Fintype A] (c : Option A) : Expressible (fun _ t => t = c) := by
  cases c with
  | some a => exact ⟨.atom a, by simp [eval]⟩
  | none =>
    have h := ex_neg (ex_finite (I := A) (P := fun a _ t => t = some a)
      (fun a => ⟨.atom a, by simp [eval]⟩))
    obtain ⟨φ, hφ⟩ := h
    exact ⟨φ, fun w t => by rw [hφ]; cases t <;> simp⟩

private theorem ex_bit (φ : Formula A) (b : Bool) :
    Expressible (fun w t => φ.eval w t = b) := by
  cases b with
  | true => exact ⟨φ, by simp⟩
  | false => exact ⟨.neg φ, by simp [eval]⟩

/-- Compile a cascade into literal Boolean formulas with inclusive prefix counts. -/
private theorem of_program [Fintype A] {B : Type} {f : List A → B} (prog : Program A f) (y : B) :
    Expressible (fun w _ => f w = y) := by
  classical
  induction prog with
  | const x => exact ex_const (x = y)
  | @extend B C _ _ f prev wt cut emit ih =>
    choose old hold using ih
    let test (i : B × A) : Formula A := .conj (old i.1) (.atom i.2)
    let coeff (i : B × A) := wt i.1 i.2
    let value (w : List A) (t : Option A) := weightSum coeff (fun i => (test i).eval w t)
    have hv (w : List A) (t : Option A) : value w t = t.elim 0 (wt (f w)) := by
      cases t <;> simp [value, weightSum, Fintype.sum_prod_type, coeff, test, eval, hold, ite_and, Finset.sum_ite_irrel]
    have past (w : List A) : total id (fun v a => value v (some a)) w = total f wt w :=
      total_ext (fun v a => hv v (some a)) w
    let cmp (b : B) (x : Option A) := Formula.threshold (B × A) coeff test (cut + x.elim 0 (wt b))
    have hc (w : List A) (t : Option A) : (cmp (f w) t).eval w t = decide (cut ≤ total f wt w) := by
      change decide (cut + _ ≤ total id (fun v a => value v (some a)) w + value w t) = _
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [past, hv, add_le_add_iff_right]
    let P (i : B × Option A × Bool) (w : List A) (t : Option A) :=
      f w = i.1 ∧ t = i.2.1 ∧ (cmp i.1 i.2.1).eval w t = i.2.2 ∧ emit i.1 i.2.2 = y
    have hi (i : B × Option A × Bool) : Expressible (P i) :=
      ex_and ⟨old i.1, hold i.1⟩ (ex_and (ex_token _) (ex_and (ex_bit _ _) (ex_const _)))
    obtain ⟨φ, hφ⟩ := ex_finite hi
    refine ⟨φ, fun w t => (hφ w t).trans ?_⟩
    constructor
    · rintro ⟨⟨b, x, bit⟩, hb, hx, hbit, hy⟩
      dsimp only at hb hx hbit hy
      subst b
      subst x
      rw [hc] at hbit
      simpa only [hbit] using hy
    · intro hy
      exact ⟨⟨f w, t, _⟩, rfl, rfl, hc w t, hy⟩

theorem program_iff_formula [Fintype A] {f : List A → Bool} :
    Program A f ↔ ∃ φ : Formula A, ∀ w, φ.eval w none = f w := by
  constructor
  · intro p
    obtain ⟨φ, hφ⟩ := of_program p true
    exact ⟨φ, fun w => Bool.eq_iff_iff.mpr (hφ w none)⟩
  · rintro ⟨φ, hφ⟩
    exact (φ.program none).congr hφ

end Formula
end CRASP.Ordinary
