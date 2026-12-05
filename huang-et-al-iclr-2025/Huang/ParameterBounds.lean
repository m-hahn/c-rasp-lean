import Huang.HypothesisClass

namespace Huang
open Communication
noncomputable section

/-- All fixed-precision scalars of bounded magnitude lie in a finite alphabet. -/
def scalarAlphabet (p B : ℕ) : Finset ℝ :=
  (Finset.Icc (-(B : ℤ)) (B : ℤ)).image (fun z : ℤ => (z : ℝ)/(2:ℝ)^p)

theorem mem_scalarAlphabet {x : ℝ} {p B : ℕ} (grid : OnGrid p x)
    (bound : |x| * 2^p ≤ B) : x ∈ scalarAlphabet p B := by
  obtain ⟨z, rfl⟩ := grid
  refine Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ?_, rfl⟩
  have pos : 0 < (2:ℝ)^p := by positivity
  rw [abs_div, abs_of_pos pos, div_mul_cancel₀ _ pos.ne'] at bound
  exact_mod_cast abs_le.mp bound

/-- A nonzero dyadic entry pays a minimum amount of squared norm. -/
theorem OnGrid.square_gap {p : ℕ} {x : ℝ} (grid : OnGrid p x) (nz : x ≠ 0) :
    ((2:ℝ)^p)⁻¹ ^ 2 ≤ x^2 := by
  simpa using (sq_le_sq₀ (by positivity) (abs_nonneg x)).mpr (grid.separated nz)

namespace Layer

variable {d H : ℕ}

def activeUnits (L : Layer d H) : Finset (Fin L.hidden) := Finset.univ.filter fun i =>
  (∃ j, L.A i j ≠ 0) ∨ L.bias i ≠ 0 ∨ (∃ j, L.B j i ≠ 0)

def unitEnergy (L : Layer d H) (i : Fin L.hidden) : ℝ :=
  (∑ j, (L.A i j)^2) + (L.bias i)^2 + ∑ j, (L.B j i)^2

/-- The nonzero rows, biases, and columns occupy boundedly many hidden units
even though the declared MLP width is unrestricted. -/
theorem active_bound (L : Layer d H) (p : ℕ) (hA : ∀ i j, OnGrid p (L.A i j))
    (hb : ∀ i, OnGrid p (L.bias i)) (hB : ∀ j i, OnGrid p (L.B j i)) :
    (L.activeUnits.card : ℝ) * ((2:ℝ)^p)⁻¹ ^ 2 ≤ ∑ i, L.unitEnergy i := by
  classical
  calc
    _ = ∑ _ ∈ L.activeUnits, ((2:ℝ)^p)⁻¹ ^ 2 := by simp
    _ ≤ ∑ i ∈ L.activeUnits, L.unitEnergy i := by
      apply Finset.sum_le_sum
      intro i hi
      obtain h | h | h := (Finset.mem_filter.mp hi).2
      · obtain ⟨j, hj⟩ := h
        have h₁ := Finset.single_le_sum (f:=fun k => (L.A i k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        unfold unitEnergy
        exact ((hA i j).square_gap hj).trans (h₁.trans
          ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))))
      · apply ((hb i).square_gap h).trans
        unfold unitEnergy
        exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
      · obtain ⟨j, hj⟩ := h
        have h₁ := Finset.single_le_sum (f:=fun k => (L.B k i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        exact ((hB j i).square_gap hj).trans (h₁.trans (le_add_of_nonneg_left (by positivity)))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
      unfold unitEnergy; positivity

theorem total_unitEnergy (L : Layer d H) :
    ∑ i, L.unitEnergy i = ((Transformer.frobenius L.A : ℝ)^2) + (∑ i, L.bias i^2) +
      (Transformer.frobenius L.B : ℝ)^2 := by
  simp only [unitEnergy, Finset.sum_add_distrib, Transformer.frobenius, NNReal.coe_mk,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [Finset.sum_comm (f:=fun i j => L.B j i ^ 2)]

end Layer
end
end Huang
