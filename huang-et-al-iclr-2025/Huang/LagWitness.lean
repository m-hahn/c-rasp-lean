import Huang.LagNorms
import Huang.LagInvariant

namespace Huang.LagLift
open Transformer Communication WindowFamily
open scoped Matrix.L2OpNorm NNReal
noncomputable section

variable {σ : Type} [Fintype σ] (T : Transformer σ)

def lagMass (a : HeadSpec) : ℝ≥0 := ∑ k ∈ Finset.range a.radius, ‖a.position k‖₊

def totalMass := ∑ h : T.HeadIndex, lagMass (T.atHead h).spec

omit [Fintype σ] in
theorem mass_le (h : T.HeadIndex) : lagMass (T.atHead h).spec ≤ totalMass T :=
  Finset.single_le_sum (f:=fun a : T.HeadIndex => lagMass (T.atHead a).spec) (fun _ _ => zero_le _) (Finset.mem_univ h)

omit [Fintype σ] in
theorem score_norm (w : ℕ) (h : (model w T).HeadIndex) :
    spectral (((model w T).atHead h).key.transpose * ((model w T).atHead h).query) ≤
    spectral ((T.atHead (oldHead T w h)).key.transpose * (T.atHead (oldHead T w h)).query) + totalMass T := by
  rw [head_get]
  change spectral ((block _ (1 : Mat w w)).transpose * block _ (band w _)) ≤ _
  rw [block_transpose, block_product, Matrix.transpose_one, Matrix.one_mul]
  apply (block_norm _ _).trans
  apply add_le_add_left
  refine le_trans ?_ (mass_le T (oldHead T w h))
  change ‖band w _‖ ≤ (lagMass _ : ℝ)
  simpa [lagMass, Real.norm_eq_abs] using band_norm (T.atHead (oldHead T w h)).spec w

theorem fixed_bound (pa : ℕ) : ∃ K : ℝ≥0, ∀ w, (model w T).fixedCost pa ≤ K := by
  classical
  let B : ℝ≥0 := T.fixedCost pa + totalMass T + T.width
  have fixed : T.fixedCost pa ≤ B := (le_add_of_nonneg_right (zero_le _)).trans (le_add_of_nonneg_right (zero_le _))
  have width : (T.width : ℝ≥0) ≤ B := le_add_of_nonneg_left (zero_le _)
  have old {x : ℝ≥0} (hm : x ∈ T.fixedCharges pa) : x ≤ T.fixedCost pa := List.le_sum_of_mem hm
  have headbound (f : T.HeadIndex → ℝ≥0) (hm : Finset.univ.sup f ∈ T.fixedCharges pa) (h) :
      f h ≤ T.fixedCost pa := (Finset.le_sup (Finset.mem_univ h)).trans (old hm)
  have layerbound (f : T.LayerIndex → ℝ≥0) (hm : Finset.univ.sup f ∈ T.fixedCharges pa) (l) :
      f l ≤ B := ((Finset.le_sup (Finset.mem_univ l)).trans (old hm)).trans fixed
  refine ⟨11 • B,fun w => List.sum_le_card_nsmul ((model w T).fixedCharges pa) B ?_⟩
  intro x hx
  simp only [fixedCharges, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa only [model, List.length_map] using (old (x:=(T.layers.length : ℝ≥0)) (by simp [fixedCharges])).trans fixed
  · exact (old (x:=(T.heads : ℝ≥0)) (by simp [fixedCharges])).trans fixed
  · exact (old (x:=(pa : ℝ≥0)) (by simp [fixedCharges])).trans fixed
  · apply Finset.sup_le
    intro h _
    rw [head_get]
    exact (show ((block _ (0 : Mat w w)).rank : ℝ≥0) ≤ T.width by exact_mod_cast value_rank (T.atHead (oldHead T w h)).value w).trans width
  · apply Finset.sup_le
    intro h _
    apply (score_norm T w h).trans
    apply (add_le_add_right (headbound (fun a => spectral ((T.atHead a).key.transpose * (T.atHead a).query)) (by simp [fixedCharges]) (oldHead T w h)) _).trans
    exact le_add_of_nonneg_right (zero_le _)
  · apply Finset.sup_le
    intro h _
    rw [head_get]
    apply (block_norm _ _).trans
    have zero : spectral (0 : Mat w w) = 0 := by simp [spectral]
    rw [zero, add_zero]
    exact (headbound (fun a => spectral (T.atHead a).value) (by simp [fixedCharges]) (oldHead T w h)).trans fixed
  · apply Finset.sup_le
    intro l _
    rw [layer_get, show (layer w _).A = padRows _ w from rfl, frob_padRows]
    exact layerbound (fun l => Transformer.frobenius (T.layers.get l).A) (by simp [fixedCharges]) (oldLayer T w l)
  · apply Finset.sup_le
    intro l _
    rw [layer_get, show (layer w _).B = padCols _ w from rfl, frob_padCols]
    exact layerbound (fun l => Transformer.frobenius (T.layers.get l).B) (by simp [fixedCharges]) (oldLayer T w l)
  · exact (readout_norm T.readout w).trans ((old (by simp [fixedCharges])).trans fixed)
  · apply Finset.sup_le
    intro a _
    apply (append_le _ _).trans
    have zero : euclidean (0 : Vec w) = 0 := by simp [euclidean]
    rw [zero, add_zero]
    exact ((Finset.le_sup (f:=fun a => euclidean (T.embed a)) (Finset.mem_univ a)).trans
      (old (by simp [fixedCharges]))).trans fixed
  · apply Finset.sup_le
    intro l _
    rw [layer_get]
    exact layerbound (fun l => euclidean (T.layers.get l).bias) (by simp [fixedCharges]) _

/-- All lag values outside this fixed finite interval are zero. -/
def radius := Finset.univ.sup fun h : T.HeadIndex => (T.atHead h).spec.radius

omit [Fintype σ] in
theorem tail_energy (rawZero : ∀ h j, T.raw h j = 0) (w : ℕ) :
    ∑ j ∈ Finset.range w, (model w T).energy j ≤
      (radius T : ℝ) * (T.layers.length*T.heads) * (totalMass T : ℝ)^2 := by
  classical
  let cap : ℝ := (T.layers.length*T.heads) * (totalMass T : ℝ)^2
  have cap_pos : 0 ≤ cap := by dsimp [cap]; positivity
  have entry (h : T.HeadIndex) (j : ℕ) : |(T.atHead h).spec.position j| ≤ totalMass T := by
    by_cases hj : j < (T.atHead h).spec.radius
    · have h₀ : ‖(T.atHead h).spec.position j‖₊ ≤ lagMass (T.atHead h).spec :=
        Finset.single_le_sum (f:=fun j => ‖(T.atHead h).spec.position j‖₊) (fun _ _ => zero_le _) (Finset.mem_range.mpr hj)
      exact h₀.trans (mass_le T h)
    · rw [(T.atHead h).spec.local' j (by omega), abs_zero]; positivity
  have point (j : ℕ) (hj : j < w) : (model w T).energy j ≤ if j < radius T then cap else 0 := by
    unfold energy
    split
    · calc
        _ ≤ ∑ _ : (model w T).HeadIndex, (totalMass T : ℝ)^2 := by
          apply Finset.sum_le_sum
          intro h _
          rw [raw_eq T w h j hj, rawZero, zero_add, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (entry _ _) _
        _ = cap := by simp [cap, HeadIndex, LayerIndex, model]
    · rename_i late
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro h _
      have le : (T.atHead (oldHead T w h)).spec.radius ≤ radius T := Finset.le_sup (f:=fun a : T.HeadIndex => (T.atHead a).spec.radius) (Finset.mem_univ _)
      rw [raw_eq T w h j hj, rawZero, (T.atHead _).spec.local' _ (by omega)]
      norm_num
  have eq : ∑ j ∈ Finset.range w, (if j < radius T then cap else 0) =
      (∑ j ∈ (Finset.range w).filter (· < radius T), cap) := by rw [Finset.sum_filter]
  apply (Finset.sum_le_sum (fun j hj => point j (Finset.mem_range.mp hj))).trans
  rw [eq]
  calc
    _ ≤ ∑ _ ∈ Finset.range (radius T), cap :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
        (fun _ _ _ => cap_pos)
    _ = _ := by simp [cap, mul_assoc]

variable [LinearOrder σ] [Nonempty σ]

/-- The uniform-cost local-score compiler. The original positional stream may
be nonzero. Its raw products must vanish and its other products must already
be shift invariant. -/
theorem witness (policy : PrecisionRule) (M : Margins) (hd : 0 < T.width)
    (params : LimitParameters policy T) (v : ∀ w, T.ValidThrough M w)
    (inv : ∀ w, T.Invariant w) (rawZero : ∀ h j, T.raw h j = 0)
    (posBound : ℝ≥0) (pos : ∀ i, euclidean (T.position i) ≤ posBound)
    (offset : ∀ o, T.eval o = T.eval 0) :
    ∃ C : ℝ, ∀ w, ∃ t : FiniteTransformer σ policy M w,
      t.model.regularizer w t.paramBits t.attBits ≤ C ∧ (windows σ policy M).Fits t (T.eval 0) w := by
  obtain ⟨_,p,pa,allow,g,heads⟩ := params
  obtain ⟨K,bound⟩ := fixed_bound T pa
  let E : ℝ := (radius T : ℝ) * (T.layers.length*T.heads) * (totalMass T : ℝ)^2
  refine ⟨p + (K:ℝ) + ((posBound+1 : ℝ≥0) : ℝ) + E, fun w => ?_⟩
  let t : FiniteTransformer σ policy M w :=
    { model := model w T, paramBits := p, attBits := pa, precision := allow,
      grid := grid T w (g w) (fun h => (heads h).2),
      logits := fun h => by rw [head_get]; exact (heads _).1,
      ordinary := ordinary T w, invariant := invariant T w (inv w), margins := valid w T hd M (v w) }
  refine ⟨t,?_,fun x _ o hw => (eval w T x o hw).trans (congrFun (offset o) x)⟩
  have hp : (model w T).posCost w ≤ posBound+1 :=
    Finset.sup_le (fun i _ => (append_le _ _).trans (add_le_add (pos i) (marker_norm w i)))
  exact add_le_add (add_le_add (add_le_add_left (show ((model w T).fixedCost pa : ℝ) ≤ K from bound w) _)
    (show ((model w T).posCost w : ℝ) ≤ ((posBound+1 : ℝ≥0) : ℝ) from hp)) (tail_energy T rawZero w)

/-- The forward translation for arbitrary local attention corrections and no
absolute positional embedding, including zero-width networks. -/
theorem relative_witness (policy : PrecisionRule) (M : Margins)
    (params : LimitParameters policy T) (v : ∀ w, T.ValidThrough M w) (pos : ∀ i, T.position i = 0) :
    ∃ C : ℝ, ∀ w, ∃ t : FiniteTransformer σ policy M w,
      t.model.regularizer w t.paramBits t.attBits ≤ C ∧ (windows σ policy M).Fits t (T.eval 0) w := by
  by_cases hd : 0 < T.width
  · apply witness T policy M hd params v
      (fun w => ⟨fun _ _ _ _ _ => ⟨fun _ _ _ _ _ => by simp only [pos],
        fun _ _ _ _ _ _ => by simp only [pos, and_self]⟩, fun _ _ _ _ _ _ _ _ => by simp only [pos]⟩)
      (fun h j => by simp [raw, pos, dot]) 0 (fun i => by simp [pos,euclidean])
    exact T.eval_constant_position (fun i => (pos i).trans (pos 0).symm)
  · let S : Transformer σ := { T with layers := [] }
    have vacuous (a : Fin T.width) : False := by have := a.isLt; omega
    have eq (s : σ) : S.scores s = T.scores s := by
      unfold scores
      apply congrArg (linear (T.readout s))
      exact funext (fun a => (vacuous a).elim)
    have hvalid (w) : S.ValidThrough M w := fun l r po hw x y hv => by
      simpa only [eq] using v w l r po hw x y hv
    have ev : S.eval 0 = T.eval 0 := by unfold Transformer.eval; simp only [eq]
    obtain ⟨per,p,pa,allow,g,_⟩ := params
    have hp : LimitParameters policy S :=
      ⟨per,p,pa,allow,fun w => ⟨(g w).1,(g w).2.1,(g w).2.2.1,
        fun h => Fin.elim0 h.1,fun l => Fin.elim0 l⟩,fun h => Fin.elim0 h.1⟩
    rw [← ev]
    exact nope_witness policy M S hp hvalid pos (fun h => Fin.elim0 h.1)

end
end Huang.LagLift
