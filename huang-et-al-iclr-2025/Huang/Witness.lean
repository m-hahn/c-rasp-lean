import Huang.Descriptions

namespace Huang
open Communication
open scoped NNReal
noncomputable section

private theorem offset_independent {σ : Type} (e : Expr σ)
    (h : e.All (Expr.inputCondition fun _ p => ∀ j, p j = p 0))
    {l r : ℕ} (x : Fin l → Option σ) (y : Fin r → Option σ) (o m : ℕ) :
    e.left m o x = e.left m 0 x ∧ e.right o x y = e.right 0 x y := by
  induction e generalizing m with
  | input tok pos =>
    exact ⟨funext fun i => congrArg (tok (x i) + ·) ((h _).trans (h _).symm),
           funext fun i => congrArg (tok (y i) + ·) ((h _).trans (h _).symm)⟩
  | const => exact ⟨rfl,rfl⟩
  | add s t ih₁ ih₂ =>
    obtain ⟨sl,sr⟩ := ih₁ h.2.1 m
    obtain ⟨tl,tr⟩ := ih₂ h.2.2 m
    constructor <;> funext i <;> simp only [Expr.left, Expr.right, sl, sr, tl, tr]
  | scale c s ih | relu s ih | step s ih =>
    obtain ⟨sl,sr⟩ := ih h.2 m
    constructor <;> funext i <;> simp only [Expr.left, Expr.right, sl, sr]
  | att a K Q v ik iq iv =>
    have kl (t) m := (ik t (h.2.1 t) m).1
    have ql (t) m := (iq t (h.2.2.1 t) m).1
    have kr (t) := (ik t (h.2.1 t) m).2
    have qr (t) := (iq t (h.2.2.1 t) m).2
    have vl (m) := (iv h.2.2.2 m).1
    constructor <;> funext i <;> simp only [Expr.left, Expr.right, kl, ql, kr, qr, vl, (iv h.2.2.2 m).2]

theorem Transformer.eval_constant_position {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ]
    (T : Transformer σ) (pos : ∀ i, T.position i = T.position 0) (o : ℕ) : T.eval o = T.eval 0 := by
  funext x i
  have inherited := T.scores_inherit_inputs (P:=fun _ p => ∀ j, p j = p 0)
    (fun z i => congrFun (pos i) z)
  unfold Transformer.eval
  dsimp only
  apply congrArg winner
  funext s
  split
  · apply congrFun (offset_independent _ (inherited s) _ (fun _ : Fin 0 => none) _ _).1
  · apply congrFun (offset_independent _ (inherited s) _ _ _ 0).2

/-- The forward translation for NoPE. A fixed network with zero position
vectors and zero score corrections itself witnesses every physical window. -/
theorem nope_witness {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ]
    (policy : PrecisionRule) (M : Margins) (T : Transformer σ)
    (params : LimitParameters policy T) (valid : ∀ w, T.ValidThrough M w)
    (pos : ∀ i, T.position i = 0) (ordinary : ∀ h : T.HeadIndex, ∀ j, (T.atHead h).spec.position j = 0) :
    ∃ C : ℝ, ∀ w, ∃ t : FiniteTransformer σ policy M w,
      t.model.regularizer w t.paramBits t.attBits ≤ C ∧ (windows σ policy M).Fits t (T.eval 0) w := by
  classical
  obtain ⟨_, p, pa, allow, grid, logits⟩ := params
  refine ⟨p + (T.fixedCost pa : ℝ), fun w => ?_⟩
  let t : FiniteTransformer σ policy M w :=
    { model := T, paramBits := p, attBits := pa, precision := allow, grid := grid w,
      logits := fun h => (logits h).1, ordinary := ordinary, margins := valid w,
      invariant := ⟨fun _ _ _ _ _ => ⟨fun _ _ _ _ _ => by simp only [pos],
        fun _ _ _ _ _ _ => by simp only [pos, and_self]⟩, fun _ _ _ _ _ _ _ _ => by simp only [pos]⟩ }
  refine ⟨t, ?_, fun x _ o _ => congrFun (T.eval_constant_position (fun i => (pos i).trans (pos 0).symm) o) x⟩
  change T.regularizer w p pa ≤ _
  simp [Transformer.regularizer, Transformer.energy, Transformer.raw, Transformer.posCost, pos,
    Transformer.euclidean, dot]
  change (Finset.range w).sup (fun _ => (0 : ℝ≥0)) ≤ 0
  exact Finset.sup_le (fun _ _ => le_rfl)

end
end Huang
