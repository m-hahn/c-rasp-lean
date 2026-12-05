import Huang.MarginCost

namespace Huang
open Communication
noncomputable section

/-- Reading an exactly representable stored parameter recovers the scalar. -/
theorem OnGrid.gridValue_eq {p : ℕ} {x : ℝ} (h : OnGrid p x) : gridValue p x = x := by
  obtain ⟨z,rfl⟩ := h
  simp only [gridValue, gridIndex, div_mul_cancel₀ _ (by positivity : (2:ℝ)^p ≠ 0)]
  rw [Int.floor_eq_iff.mpr (show (z:ℝ) ≤ z+1/2 ∧ z+1/2 < (z:ℝ)+1 by constructor <;> linarith)]

/-- A table entry can be read at a finer storage precision even when the head
rounds the sum of that entry and a data-dependent score on a coarser grid. -/
theorem OnGrid.read_attention {p q : ℕ} {x : ℝ} (h : OnGrid p x) (le : p ≤ q)
    (pa m : ℕ) (s η : ℝ) :
    gridIndex pa (s + gridValue q x) = gridIndex pa (s+x) ∧
    expWeight pa m (s + gridValue q x) = expWeight pa m (s+x) ∧
    (HeadSpec.AwayFromBoundaries pa η (s + gridValue q x) ↔
      HeadSpec.AwayFromBoundaries pa η (s+x)) := by simp [(h.mono le).gridValue_eq]

/-- Joint budget for storage bits, attention bits, and the margin certificate. -/
theorem Certified.numerical_charges_le {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ]
    {w : ℕ} (t : Certified σ w) :
    (t.net.paramBits : ℝ) + t.net.attBits + t.margin.cost ≤ (certifiedWindows σ).cost t := by
  apply add_le_add_right
  have ha : (t.net.attBits : NNReal) ≤ t.net.model.fixedCost t.net.attBits :=
    List.le_sum_of_mem (by simp [Transformer.fixedCharges])
  have ha' : (t.net.attBits : ℝ) ≤ t.net.model.fixedCost t.net.attBits := by exact_mod_cast ha
  unfold Transformer.regularizer
  exact (add_le_add_left ha' _).trans ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by unfold Transformer.energy; positivity)))

/-- The budget bounds the distance from a rounding boundary in absolute
score units, even if different models declare different head precisions. -/
theorem Certified.absolute_attention_margin {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ]
    {w b : ℕ} (t : Certified σ w) (hc : (certifiedWindows σ).cost t ≤ b) :
    (Margins.ofBudget b).η / (2:ℝ)^b ≤ t.margin.η / (2:ℝ)^t.net.attBits := by
  have numerical := t.numerical_charges_le.trans hc
  have cost : t.margin.cost ≤ b := (le_add_of_nonneg_left (add_nonneg
    (Nat.cast_nonneg (α:=ℝ) t.net.paramBits) (Nat.cast_nonneg (α:=ℝ) t.net.attBits))).trans numerical
  have bits : t.net.attBits ≤ b := by
    exact_mod_cast (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) t.net.paramBits)).trans
      ((le_add_of_nonneg_right t.margin.cost_nonneg).trans numerical)
  exact div_le_div₀ t.margin.η_pos.le (Margins.budget_weaker cost).1 (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) bits)

theorem Transformer.ParametersOnGrid.mono {σ : Type} {T : Transformer σ} {w p q : ℕ}
    (h : T.ParametersOnGrid w p) (le : p ≤ q) : T.ParametersOnGrid w q :=
  ⟨fun a i => (h.1 a i).mono le, fun j hj i => (h.2.1 j hj i).mono le,
   fun s i => (h.2.2.1 s i).mono le,
   fun a i j => let hs := h.2.2.2.1 a i j
                ⟨hs.1.mono le, hs.2.1.mono le, hs.2.2.mono le⟩,
   fun l => let hs := h.2.2.2.2 l
            ⟨fun i j => (hs.1 i j).mono le, fun i j => (hs.2.1 i j).mono le,
             fun i => (hs.2.2 i).mono le⟩⟩

namespace FiniteTransformer
variable {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ] {M : Margins} {w : ℕ}

/-- Widen only the parameter grid. The head precision and the proofs about
the executed model are copied verbatim. -/
def widenStorage (t : FiniteTransformer σ .separate M w) (p : ℕ) (le : t.paramBits ≤ p) :
    FiniteTransformer σ .separate M w :=
  { t with paramBits := p, precision := trivial, grid := t.grid.mono le }

theorem widenStorage_cost (t : FiniteTransformer σ .separate M w) (p : ℕ) (le : t.paramBits ≤ p) :
    (windows σ .separate M).cost (t.widenStorage p le) =
    (windows σ .separate M).cost t + ((p : ℝ) - t.paramBits) := by
  change t.model.regularizer w p t.attBits = t.model.regularizer w t.paramBits t.attBits + _
  unfold Transformer.regularizer
  ring

end FiniteTransformer
end
end Huang
