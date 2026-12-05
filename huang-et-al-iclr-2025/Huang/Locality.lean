import Huang.HypothesisClass

namespace Huang
open Communication
noncomputable section

namespace Transformer
variable {σ : Type} [Fintype σ]

theorem crop_cost_with_lag (T : Transformer σ) {r w j : ℕ} (p pa : ℕ) (h : T.HeadIndex)
    (lo : r ≤ j) (hi : j < w) :
    T.regularizer r p pa + (T.raw h j)^2 ≤ T.regularizer w p pa := by
  have pos : T.posCost r ≤ T.posCost w := Finset.sup_mono (Finset.range_mono (by omega))
  have energy_pos (t) : 0 ≤ T.energy t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have subset : Finset.range r ⊆ Finset.range w := Finset.range_mono (by omega)
  have tail : j ∈ Finset.range w \ Finset.range r := by simpa using And.intro hi lo
  have tailCost := Finset.single_le_sum (f:=T.energy) (fun i _ => energy_pos i) tail
  have one := Finset.single_le_sum (f:=fun h => (T.raw h j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ h)
  change _ ≤ T.energy j at one
  unfold regularizer
  have tail_eq : (∑ i ∈ Finset.range w \ Finset.range r, T.energy i) + (∑ i ∈ Finset.range r, T.energy i)
      = ∑ i ∈ Finset.range w, T.energy i := Finset.sum_sdiff subset
  have pos' : (T.posCost r : ℝ) ≤ (T.posCost w : ℝ) := pos
  rw [← tail_eq, add_assoc ((p : ℝ) + T.fixedCost pa + T.posCost r)]
  apply add_le_add (add_le_add_left pos' _)
  rw [add_comm]
  exact add_le_add_right (one.trans tailCost) _

end Transformer

variable {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ] {policy M} {f : Task σ}

/-- A fixed earlier optimum witnesses an arbitrarily small cost gap at all
sufficiently late stages. The proof uses a supremum of the actual optima. -/
theorem optimum_gap (a : Stage → ℝ) (C δ : ℝ) (hd : 0 < δ) (upper : ∀ m, a m ≤ C) :
    ∃ (s : Stage) (N : ℕ), s.val ≤ N ∧ ∀ m : Stage, N ≤ m.val →
      a m + 1/(m.val : ℝ) < a s + δ^2 := by
  let peak := sSup (Set.range a)
  have peak_le (m : Stage) : a m ≤ peak := le_csSup ⟨C, by rintro _ ⟨n, rfl⟩; exact upper n⟩
      (Set.mem_range_self m)
  have near : peak - δ^2/2 < peak := by nlinarith [sq_pos_of_pos hd]
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_lt_of_lt_csSup (Set.range_nonempty a) near
  obtain ⟨b, hb⟩ := exists_nat_gt (2 / δ^2)
  refine ⟨s, max s.val b, le_max_left .., fun m late => ?_⟩
  have mb : b ≤ m.val := by omega
  have hm : 0 < (m.val : ℝ) := by exact_mod_cast m.property
  have small : 1 / (m.val : ℝ) < δ^2/2 := by
    have := (div_lt_iff₀ (sq_pos_of_pos hd)).mp (hb.trans_le (show (b : ℝ) ≤ (m.val : ℝ) by exact_mod_cast mb))
    apply (div_lt_iff₀ hm).mpr
    linarith
  linarith [peak_le m]

/-- Appendix B.1. A bounded near-minimizing run has a single cutoff, independent
of stage, beyond which every raw causal positional score vanishes. -/
theorem uniform_locality (r : (windows σ policy M).Run f) (bounded : (windows σ policy M).Bounded r) :
    ∃ R : ℕ, ∀ (m : Stage) (h : (r.model m).model.HeadIndex) (j : ℕ), R ≤ j → j < 3*m.val →
      (r.model m).model.raw h j = 0 := by
  classical
  let W := windows σ policy M
  obtain ⟨C, hC⟩ := bounded
  let P := ⌈C⌉₊
  let δ : ℝ := ((2:ℝ)^(4*P))⁻¹
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s,N,hs,gap⟩ := optimum_gap (W.optimum f) C δ hd
    (fun m => (W.optimum_le (r.trained m)).trans (hC m))
  refine ⟨3*N, fun m h j lo hi => ?_⟩
  have sm : s.val ≤ m.val := by omega
  have late := gap m (by omega)
  let a := W.optimum f
  let t := r.model m
  let crop := t.crop (r:=3*s.val) (by omega)
  have fit : crop ∈ W.Training f s := by
    intro x hx o ho
    exact r.trained m x (hx.trans sm) o (by omega)
  have cut := t.model.crop_cost_with_lag (r:=3*s.val) t.paramBits t.attBits h (by omega) hi
  have opt : a s ≤ t.model.regularizer (3*s.val) t.paramBits t.attBits := W.optimum_le fit
  have chosen : t.model.regularizer (3*m.val) t.paramBits t.attBits ≤ a m + 1 / (m.val : ℝ) := r.nearMin m
  have cheap : (t.model.raw h j)^2 < δ^2 := by dsimp only [a] at *; linarith
  by_contra hn
  have grid := t.model.raw_grid hi t.grid h
  have bits : t.paramBits ≤ P := by
    exact_mod_cast ((t.model.precision_le_cost (3*m.val) t.paramBits t.attBits).trans (hC m)).trans (Nat.le_ceil C)
  have lower : δ ≤ |t.model.raw h j| := (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 4*t.paramBits ≤ 4*P by omega))).trans (grid.separated hn)
  have square := (sq_le_sq₀ hd.le (abs_nonneg _)).mpr lower
  rw [sq_abs] at square
  exact (not_lt_of_ge square) cheap

end
end Huang
