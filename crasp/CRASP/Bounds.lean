import CRASP.Semantics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A linear bound on the magnitude of signed count registers. -/
namespace CRASP
variable {σ : Type}

def Term.bound {s} : Term σ s → ℕ
  | .cond _ a b => max a.bound b.bound
  | .add a b | .sub a b => a.bound + b.bound
  | .localCount lags _ => lags.card
  | _ => 1

private theorem units_bound {ι : Type} (s : Finset ι) (p : ι → Bool) :
    |(∑ j ∈ s, (if p j then 1 else 0 : ℤ) : ℤ)| ≤ (s.card : ℤ) := by
  rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => by split <;> norm_num))]
  calc
    _ ≤ ∑ _ ∈ s, (1:ℤ) := Finset.sum_le_sum (fun j _ => by cases p j <;> decide)
    _ = _ := by simp

variable [DecidableEq σ]

theorem Term.eval_bound {s} (t : Term σ s) (w : ℕ → σ) (i : ℕ) :
    match s, t with
    | .bit, _ => True
    | .count, t => |t.eval w i| ≤ (t.bound : ℤ) * (i+1) := by
  induction t <;> try trivial
  case one =>
    simp [eval,bound]
    split <;> rw [abs_of_nonneg (by decide)] <;> linarith [Nat.cast_nonneg (α:=ℤ) i]
  case add a b ha hb =>
    exact (abs_add_le ..).trans (by simpa [bound,add_mul] using add_le_add ha hb)
  case sub a b ha hb =>
    exact (abs_sub ..).trans (by simpa [bound,add_mul] using add_le_add ha hb)
  case cond p a b _ ha hb =>
    simp only [eval,bound]
    split
    · exact ha.trans (by gcongr; exact le_max_left ..)
    · exact hb.trans (by gcongr; exact le_max_right ..)
  case count p _ => simpa [eval,bound] using units_bound (Finset.range (i+1)) (p.eval w)
  case localCount l p _ =>
    apply (units_bound l (fun d => decide (d < i) && p.eval w (i-d))).trans
    simp only [bound]
    nlinarith [Nat.cast_nonneg (α:=ℤ) l.card, Nat.cast_nonneg (α:=ℤ) i]

end CRASP
