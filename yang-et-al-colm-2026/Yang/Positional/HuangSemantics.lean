import Huang.CRASPCompile
import Yang.Positional.Counts

namespace Yang.Positional
open Huang.CRASP
variable {A : Type}

/-- History at Huang's one-based position i, with the most recent letter first. -/
def history (s : ℕ → A) : ℕ → List A
  | 0 => []
  | i+1 => s (i+1) :: history s i

@[simp] theorem history_length (s : ℕ → A) (i : ℕ) : (history s i).length = i := by
  induction i <;> simp [history, *]

theorem history_drop (s : ℕ → A) (i k : ℕ) : (history s i).drop k = history s (i-k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih => cases i <;> simp [history, ih]

theorem history_letters (w : List A) (a : A) (i : ℕ) (hi : i ≤ w.length) :
    history (letters w a) i = (w.take i).reverse := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [history, ih (by omega), List.take_succ_eq_append_getElem (by omega)]
    simp only [letters, Nat.add_sub_cancel, List.getElem?_eq_getElem (show i < w.length by omega), Option.getD_some, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]

/-- Boolean observations on a real position; zero is handled by each Huang operation. -/
def Realizes [DecidableEq A] (T : Term A k) (f : List A → Value k) :=
  ∀ s i, f (history s i) = T.eval s i

theorem longer (k : ℕ) : Window (fun w : List A => decide (k < w.length)) :=
  ⟨k+1, 1, by decide, by intro h l r hk _; simp only [List.length_append];
                          simp [show k < h.length+l.length by omega, show k < h.length+r.length by omega]⟩

private theorem residue_eq (φ : Unary) (n : ℕ) : φ.test (n % φ.period.val) = φ.test n := by
  have H (i k : ℕ) : φ.test (i + φ.period.val*k) = φ.test i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, φ.periodic, ih]
  simpa only [Nat.mod_add_div] using (H (n%φ.period.val) (n/φ.period.val)).symm

variable [Fintype A] [DecidableEq A]

private def Repr : (k : Kind) → (List A → Value k) → Prop
  | .bit => Enriched
  | .count => Numeric

/-- Count registers may be unbounded. Only their comparisons need finite
observations; conditionals select among finitely many affine counter expressions. -/
theorem normal_of_term (T : Term A k) : ∃ f, Repr k f ∧ Realizes T f := by
  have live := Enriched.of_window (longer (A := A) 0)
  induction T with
  | token a =>
    let f (w : List A) := decide (w.head? = some a)
    have h : Window f := ⟨1, 1, by decide, by rintro (_|⟨b, w⟩) l r hk _ <;> simp_all [f]⟩
    exact ⟨f, Enriched.of_window h, fun s i => by cases i <;> simp [f, history, Term.eval]⟩
  | truth => exact ⟨_, live, fun s i => by simp [Term.eval, Nat.pos_iff_ne_zero]⟩
  | position φ =>
    let pos (w : List A) := φ.test (w.length%φ.period.val)
    have pe := Enriched.of_window ((Window.phase (A := A) _ φ.period.property).map φ.test)
    exact ⟨_, live.combine pe (· && ·), fun s i => by
      simp only [history_length, Term.eval, Nat.pos_iff_ne_zero]
      exact congrArg (fun x => decide (i ≠ 0) && x) (residue_eq φ i)⟩
  | neg p ih =>
    obtain ⟨f, h, e⟩ := ih
    exact ⟨_, live.combine (show Enriched f from h) (fun b t => b && !t),
      fun s i => by simp [Term.eval, e s i, Nat.pos_iff_ne_zero]⟩
  | conj p q ih jh =>
    obtain ⟨f, h, e⟩ := ih
    obtain ⟨g, j, d⟩ := jh
    exact ⟨_, Enriched.combine h j (· && ·), fun s i => congrArg₂ (· && ·) (e s i) (d s i)⟩
  | le p q ih jh =>
    obtain ⟨f, h, e⟩ := ih
    obtain ⟨g, j, d⟩ := jh
    exact ⟨_, live.combine (Numeric.le h j) (· && ·), fun s i => by
      apply Bool.eq_iff_iff.mpr
      simp [Term.eval, e s i, d s i, Nat.pos_iff_ne_zero]⟩
  | one => exact ⟨_, Numeric.bounded (live.map (fun x => if x then (1:ℤ) else 0)),
    fun s i => by cases i <;> simp [Term.eval]⟩
  | add p q ih jh =>
    obtain ⟨f, h, e⟩ := ih
    obtain ⟨g, j, d⟩ := jh
    exact ⟨_, Numeric.add h j, fun s i => congrArg₂ (·+·) (e s i) (d s i)⟩
  | sub p q ih jh =>
    obtain ⟨f, h, e⟩ := ih
    obtain ⟨g, j, d⟩ := jh
    exact ⟨_, Numeric.add h (Numeric.neg j), fun s i => by simp [e s i, d s i, Term.eval, sub_eq_add_neg]⟩
  | cond p a b ih ah bh =>
    obtain ⟨u, pu, eu⟩ := ih
    obtain ⟨f, h, e⟩ := ah
    obtain ⟨g, j, d⟩ := bh
    exact ⟨_, Numeric.branch pu h j, fun s i => by simp [Term.eval, eu s i, e s i, d s i]⟩
  | count p ih =>
    obtain ⟨f, h, e⟩ := ih
    have zero (s : ℕ → A) := p.eval_sos s
    refine ⟨_, Numeric.sum (Enriched.map h (fun b => if b then (1:ℤ) else 0)), ?_⟩
    intro s i
    induction i with
    | zero => simp only [history, sumSignal, Term.eval, Finset.sum_range_succ, Finset.sum_range_zero, zero, Bool.false_eq_true, if_false, add_zero]
    | succ i ih =>
      change sumSignal _ (history s i) + _ = _
      rw [ih]
      change _ + (if f (history s (i+1)) then 1 else 0) = _
      rw [e s (i+1)]
      simp only [Term.eval, Finset.sum_range_succ]
  | localCount lags p ih =>
    obtain ⟨f, h, e⟩ := ih
    let sig (j : ↥lags) (w : List A) : ℤ := if j.val < w.length ∧ f (w.drop j.val) then 1 else 0
    have hh (j : ↥lags) : Enriched (sig j) :=
      ((Enriched.of_window (longer j.val)).combine (Enriched.delay h j.val)
        (fun a b => if a && b then (1:ℤ) else 0)).congr (by simp [sig])
    refine ⟨_, Numeric.bounded ((Enriched.table 0 hh).map (fun t => ∑ j, t j)), ?_⟩
    intro s i
    simp only [sig, Term.eval, history_drop, history_length, e s, Bool.and_eq_true, decide_eq_true_eq]
    exact Finset.sum_coe_sort lags (fun x => if x < i ∧ p.eval s (i-x) then (1:ℤ) else 0)

end Yang.Positional
