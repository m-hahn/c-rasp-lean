import Mathlib.Tactic
import Mathlib.Data.BitVec

/-! Polynomial-size one-way messages and bounded real-vector quantization. -/

namespace Huang.Communication

noncomputable section

/-- Internally `n` indexes halves of length `n+2`. The singleton SOS case is
handled separately when stating the communication bound. -/
abbrev half (n : ℕ) := n + 2

def unitError (k n : ℕ) : ℝ := ((half n : ℝ) ^ k)⁻¹

theorem unitError_pos (k n) : 0 < unitError k n := by unfold unitError half; positivity

theorem unitError_add (k t n) : unitError (k+t) n = unitError k n * unitError t n := by
  simp [unitError, pow_add, mul_comm]

theorem shrink (A : ℝ) : ∃ t, ∀ k n, A * unitError (k+t) n ≤ unitError k n := by
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt A (by norm_num : (1:ℝ) < 2)
  refine ⟨t, fun k n => ?_⟩
  have hb : (2:ℝ) ≤ half n := by simp [half]
  have h : A * unitError t n ≤ 1 := by
    rw [unitError, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact ht.le.trans (pow_le_pow_left₀ (by norm_num) hb t)
  rw [unitError_add, mul_left_comm, ← mul_one (unitError k n)]
  nlinarith [mul_le_mul_of_nonneg_left h (unitError_pos k n).le]

/-- Every fixed-length message has a polynomial-size alphabet. -/
structure Sketch (Alice : ℕ → Type) where
  Msg : ℕ → Type
  finiteMsg : ∀ n, Fintype (Msg n)
  send : ∀ n, Alice n → Msg n
  degree : ℕ
  size : ∀ n, @Fintype.card _ (finiteMsg n) ≤ half n ^ degree

attribute [instance] Sketch.finiteMsg

namespace Sketch

variable {A : ℕ → Type}

def empty : Sketch A where
  Msg _ := Unit
  finiteMsg _ := inferInstance
  send _ _ := ()
  degree := 0
  size _ := by simp

def pair (s t : Sketch A) : Sketch A where
  Msg n := s.Msg n × t.Msg n
  finiteMsg _ := inferInstance
  send n a := (s.send n a, t.send n a)
  degree := s.degree + t.degree
  size n := by simpa [pow_add] using Nat.mul_le_mul (s.size n) (t.size n)

def family {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → Sketch A) : Sketch A where
  Msg n := ∀ i, (s i).Msg n
  finiteMsg _ := inferInstance
  send n a i := (s i).send n a
  degree := ∑ i, (s i).degree
  size n := by
    rw [Fintype.card_pi, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' fun i _ => (s i).size n

/-- A message of polynomial cardinality fits into the stated number of bits.
The map into `BitVec` is injective, so Bob can recover the message. -/
theorem bits (s : Sketch A) (n) :
    Nonempty (s.Msg n ↪ BitVec (2 * s.degree * Nat.log2 (half n))) := by
  classical
  suffices h : Nonempty (s.Msg n ↪ Fin (2 ^ (2 * s.degree * Nat.log2 (half n)))) from
    h.map fun e => e.trans BitVec.equivFin.symm.toEquiv.toEmbedding
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  have hn : 0 < Nat.log2 (half n) := Nat.le_log2 (by simp [half]) |>.2 (by simp [half])
  have h : half n ≤ 2 ^ (2 * Nat.log2 (half n)) :=
    (Nat.lt_log2_self (n := half n)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ half n ^ s.degree := s.size n
    _ ≤ (2 ^ (2 * Nat.log2 (half n))) ^ s.degree := Nat.pow_le_pow_left h _
    _ = _ := by rw [← pow_mul]; ring_nf

end Sketch

/-- Fixed point with a signed offset, encoded as a natural below a polynomial
bound. The reconstruction error is less than one unit of the chosen grid. -/
def quantize (B k n : ℕ) (x : ℝ) : Fin ((2*B+1) * half n ^ k + 1) :=
  Fin.ofNat' _ ⌊(x + B) * (half n : ℝ)^k⌋₊

def restore (B k n : ℕ) (i : Fin ((2*B+1) * half n ^ k + 1)) : ℝ :=
  i.val / (half n : ℝ)^k - B

theorem quantize_error {B k n : ℕ} {x : ℝ} (hx : |x| ≤ B) :
    |restore B k n (quantize B k n x) - x| ≤ unitError k n := by
  obtain ⟨lo, hi⟩ := abs_le.mp hx
  have pos : 0 < (half n : ℝ)^k := by unfold half; positivity
  have hy : 0 ≤ (x+B) * (half n : ℝ)^k := mul_nonneg (by linarith) pos.le
  have upper : (x+B) * (half n : ℝ)^k ≤ ((2*B+1) * half n^k : ℕ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
  have idx := Nat.floor_le_of_le upper
  have hval : (quantize B k n x).val = ⌊(x+B) * (half n : ℝ)^k⌋₊ :=
    Nat.mod_eq_of_lt (by omega)
  rw [restore, hval, unitError, abs_le]
  have h₁ := Nat.floor_le hy
  have h₂ := Nat.lt_floor_add_one ((x+B) * (half n : ℝ)^k)
  generalize (half n : ℝ)^k = z at *
  constructor
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    field_simp [pos.ne']; linarith
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    field_simp [pos.ne']; linarith

def quantizedSketch {A} (B k : ℕ) (x : ∀ n, A n → ℝ) : Sketch A where
  Msg n := Fin ((2*B+1) * half n^k + 1)
  finiteMsg _ := inferInstance
  send n a := quantize B k n (x n a)
  degree := (2*B+2) + k
  size n := by
    rw [Fintype.card_fin, pow_add]
    have h : 2*B+2 ≤ half n ^ (2*B+2) := (Nat.le_of_lt (Nat.lt_two_pow_self)).trans
      (Nat.pow_le_pow_left (by simp [half]) _)
    have hp : 0 < half n ^ k := by unfold half; positivity
    exact (show (2*B+1)*half n^k+1 ≤ (2*B+2)*half n^k by nlinarith).trans
      (Nat.mul_le_mul_right _ h)

end
end Huang.Communication
