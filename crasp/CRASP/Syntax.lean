import Mathlib.Data.Finset.Basic
import Mathlib.Data.PNat.Defs

/-! Two-sorted C-RASP with periodic predicates and finite sets of causal lags. -/
namespace CRASP

structure Unary where
  period : ℕ+
  test : ℕ → Bool
  periodic : ∀ i, test (i + period.val) = test i

inductive Kind where | bit | count

inductive Term (σ : Type) : Kind → Type where
  | token (a : σ) : Term σ .bit
  | truth : Term σ .bit
  | position (φ : Unary) : Term σ .bit
  | neg (p : Term σ .bit) : Term σ .bit
  | conj (p q : Term σ .bit) : Term σ .bit
  | le (a b : Term σ .count) : Term σ .bit
  | one : Term σ .count
  | add (a b : Term σ .count) : Term σ .count
  | sub (a b : Term σ .count) : Term σ .count
  | cond (p : Term σ .bit) (a b : Term σ .count) : Term σ .count
  | count (p : Term σ .bit) : Term σ .count
  | localCount (lags : Finset ℕ) (p : Term σ .bit) : Term σ .count

def Term.NoPE {σ s} : Term σ s → Prop
  | .position _ | .localCount .. => False
  | .token _ | .truth | .one => True
  | .neg p | .count p => p.NoPE
  | .conj a b | .le a b | .add a b | .sub a b => a.NoPE ∧ b.NoPE
  | .cond p a b => p.NoPE ∧ a.NoPE ∧ b.NoPE

structure Program (σ : Type) where
  output : Term σ .bit
  empty : Bool

end CRASP
