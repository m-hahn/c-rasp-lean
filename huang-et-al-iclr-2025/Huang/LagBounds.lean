import Huang.LagLift

namespace Huang.LagLift
open Transformer
open scoped Matrix.L2OpNorm
noncomputable section

def shift (w k : ℕ) : Mat w w := fun i j => if i.val+k = j.val then 1 else 0

private theorem sum_at {w : ℕ} (a : ℕ) (f : Fin w → ℝ) :
    (∑ j, if a = j.val then f j else 0) = if h : a < w then f ⟨a,h⟩ else 0 := by
  by_cases h : a < w
  · have eq (j : Fin w) : a = j.val ↔ j = ⟨a,h⟩ := by simp [Fin.ext_iff, eq_comm]
    simp [eq, h]
  · have ne (j : Fin w) : a ≠ j.val := by have := j.isLt; omega
    simp [ne, h]

theorem shift_norm (w k : ℕ) : ‖shift w k‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  change ‖(EuclideanSpace.equiv (Fin w) ℝ).symm ((shift w k).mulVec x)‖ ≤ ‖x‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  let f (j : Fin w) := ‖x j‖^2
  have row (i : Fin w) : ‖(shift w k).mulVec x i‖^2 = ∑ j, if i.val+k = j.val then f j else 0 := by
    simp only [Matrix.mulVec, dotProduct, shift, ite_mul, one_mul, zero_mul, sum_at]
    split <;> simp [f]
  change (∑ i, ‖(shift w k).mulVec x i‖^2) ≤ ∑ j, f j
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : k ≤ j.val
  · have eq (i : Fin w) : i.val+k = j.val ↔ j.val-k = i.val := by omega
    simp only [eq, sum_at]
    split <;> simp [f, sq_nonneg]
  · have ne (i : Fin w) : i.val+k ≠ j.val := by omega
    simp [ne, f, sq_nonneg]

theorem band_as_sum (h : Communication.HeadSpec) (w : ℕ) :
    band w h.position = ∑ k ∈ Finset.range h.radius, h.position k • shift w k := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, shift, mul_ite, mul_one, mul_zero, band]
  by_cases le : i ≤ j
  · have eq (k : ℕ) : i.val+k = j.val ↔ k = j.val-i.val := by have := Fin.le_def.mp le; omega
    simp only [le, if_true, eq, Finset.sum_ite_eq', Finset.mem_range]
    split
    · rfl
    · exact h.local' _ (by omega)
  · have ne (k : ℕ) : i.val+k ≠ j.val := by have := Fin.lt_def.mp (lt_of_not_ge le); omega
    simp [le, ne]

/-- The window can grow while the operator-norm charge for the entire relative
score table stays bounded by the sum of its finitely many absolute entries. -/
theorem band_norm (h : Communication.HeadSpec) (w : ℕ) :
    ‖band w h.position‖ ≤ ∑ k ∈ Finset.range h.radius, |h.position k| := by
  rw [band_as_sum h w]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (shift_norm w k)

end
end Huang.LagLift
