import Huang.WindowToLimit
import Huang.RoutingParameters
import Huang.RoutingExecution
import Huang.LagWitness

/-! Theorem 7 uses the finite-window compiler below and the finite descriptions
constructed in `Huang.WindowToLimit`. Each candidate pays for parameter
precision, attention precision, and its own margin certificate. -/

namespace Huang.Routing
open Communication Transformer
noncomputable section

private theorem score_margin (M : Margins) (p : ℕ) {z : ℝ} (h : z = 0 ∨ z = -magnitude p) :
    HeadSpec.AwayFromBoundaries p M.η z := by
  rcases h with rfl|rfl
  · simpa using integer_margin p M 0
  · simpa [magnitude] using integer_margin p M (-((p:ℤ)+2))

variable {σ P : Type} [Fintype P] (T : Transformer σ) (c : Context σ P) (o D p : ℕ) (hd : 0 < D) (s : Start c)
variable (M : Margins)

theorem first_safe : (firstLayer T.width D T.heads p).Safe c M (fun j => (base T c o D hd s j).pack) := by
  refine ⟨?_,fun u => Fin.elim0 u⟩
  intro h i j _
  by_cases z : h.val = 0
  · have eq : (firstLayer T.width D T.heads p).heads h = firstHead T.width D p := if_pos z
    change HeadSpec.AwayFromBoundaries _ _ (logits _ c (fun j => (base T c o D hd s j).pack) i j)
    rw [eq,first_rule]
    apply score_margin M p
    split <;> simp
  · have eq : (firstLayer T.width D T.heads p).heads h = silent _ p := if_neg z
    change HeadSpec.AwayFromBoundaries _ _ (logits _ c (fun j => (base T c o D hd s j).pack) i j)
    rw [eq,logits,silent_score]
    simpa [silent,ordinary] using integer_margin p M 0

theorem second_safe :
    (secondLayer T.width T.heads p (fun u : Fin D => T.position u.val)).Safe c M (fun j => (broadcast T c o D hd s j).pack) := by
  refine ⟨?_,fun u h => by contradiction⟩
  intro h i j _
  let L := secondLayer T.width T.heads p (fun u : Fin D => T.position u.val)
  induction h using Fin.addCases with
  | left a =>
    have eq : L.heads (a.castAdd T.heads) = secondHead T.width p a := by simp [L,secondLayer]
    change HeadSpec.AwayFromBoundaries _ _ (logits (L.heads _) c (fun j => (broadcast T c o D hd s j).pack) i j)
    rw [eq,second_rule]
    apply score_margin M p
    split <;> simp
  | right a =>
    have eq : L.heads (a.natAdd D) = silent _ p := by simp [L,secondLayer]
    change HeadSpec.AwayFromBoundaries _ _ (logits (L.heads _) c (fun j => (broadcast T c o D hd s j).pack) i j)
    rw [eq,logits,silent_score]
    simpa [silent,ordinary] using integer_margin p M 0

include s in
theorem run (period : ∀ i, T.position (i%D) = T.position i) :
    (safeRun c M T.layers (initial c 0 T) → safeRun c M (core T D p hd).layers (initial c o (core T D p hd))) ∧
    ∀ i a, readScores c o (core T D p hd) i a = readScores c 0 T i a := by
  have stack := main_stack c D p M T.layers (ready T c o D hd s)
  have ss := first_safe T c o D p hd s M
  have st := second_safe T c o D p hd s M
  constructor
  · intro hs
    rw [initial_core T c o D p hd s]
    change _ ∧ safeRun c M (_::_) _
    refine ⟨ss,?_⟩
    rw [first_next T c o D p hd s]
    refine ⟨st,?_⟩
    rw [second_next T c o D p hd s period]
    exact stack.1 hs
  · intro i a
    unfold readScores
    rw [initial_core T c o D p hd s]
    change dot (primary (D:=D) (T.readout a)).pack (execute c (List.map (mainLayer D p) T.layers) _ i) = _
    dsimp only
    rw [first_next (H:=T.heads) T c o D p hd s,second_next (H:=T.heads) T c o D p hd s period,stack.2,dot_primary]
    rfl

variable [Fintype σ] [LinearOrder σ] [Nonempty σ]
omit [Fintype P]

theorem eval (M : Margins) (period : ∀ i, T.position (i%D) = T.position i) :
    (core T D p hd).eval o = T.eval 0 := by
  funext x
  apply eval_eq_of_valid_scores
  intro l r sz a b hv i t
  have pos : 0 < l+r := sz ▸ Nat.succ_pos _
  exact (run T (Context.split a b) o D p hd (Start.ofSplit pos hv) M period).2 i t

theorem valid (w : ℕ) (period : ∀ i, T.position (i%D) = T.position i) (dpos : 0 < T.width)
    (v : T.ValidThrough M w) : (core T D p hd).ValidThrough M w := by
  apply (validThrough_iff _ (show 0 < width T.width D by dsimp [width]; omega) _ _).mpr
  intro l r sz hw a b hv
  obtain ⟨safe,gap⟩ := (validThrough_iff T dpos M w).mp v l r sz hw a b hv
  obtain ⟨valid,eq⟩ := run T (Context.split a b) 0 D p hd (Start.ofSplit sz hv) M period
  exact ⟨valid safe,fun i => (funext (eq i)).symm ▸ gap i⟩

/-- Turn every periodic, locally biased limit transformer into ordinary
position-shift-invariant models of uniformly bounded cost. -/
theorem limitToWindow (M : Margins) : LimitToWindow σ .separate M := by
  intro T params hv
  by_cases zero : T.width = 0
  · exact LagLift.relative_witness T .separate M params hv (fun _ => funext (fun a => by have := a.isLt; omega))
  obtain ⟨⟨D,per⟩,bits,p,_,g,log⟩ := params
  let C := core T D.val p D.property
  have period (i : ℕ) := (T.position_mod D per i).symm
  have eq (o) : C.eval o = T.eval 0 := eval T o _ p _ M period
  let B := Finset.univ.sup (fun i : Fin D.val => euclidean (positional (d:=T.width) (unitVec i)).pack)
  have posBound (i : ℕ) : euclidean (C.position i) ≤ B :=
    Finset.le_sup (f:=fun i : Fin D.val => euclidean (positional (d:=T.width) (unitVec i)).pack)
      (Finset.mem_univ (⟨i%D.val,Nat.mod_lt _ D.property⟩ : Fin D.val))
  have wit := LagLift.witness C .separate M (show 0 < width T.width D by dsimp [width]; omega)
    (parameters T D p D.property g log) (fun w => valid T D p D.property M w period (by omega) (hv w))
    (invariant D.property) (raw_zero D.property) B posBound (fun o => (eq o).trans (eq 0).symm)
  simpa only [eq 0] using wit

end
end Huang.Routing

namespace Huang
variable {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ]

/-- Length generalization with common prescribed margins and separate storage
and attention precision. Both architecture translations are constructed. -/
theorem theorem7_fixed (M : Margins) (f : Task σ) : Realizable .separate M f ↔ Guaranteed .separate M f :=
  theorem7_of_window_translations .separate M (Routing.limitToWindow M) (PeriodicLift.windowToLimit M) f

/-- Length generalization with each model paying for its own margin certificate
and for its two precisions. No translation or margin alignment is assumed. -/
theorem theorem7 (f : Task σ) :
    (∃ M, Realizable .separate M f) ↔ Nonempty ((certifiedWindows σ).Run f) ∧
      ∀ r : (certifiedWindows σ).Run f, (certifiedWindows σ).Bounded r ∧ (certifiedWindows σ).Generalizes r :=
  certified_iff_of_translations f Routing.limitToWindow PeriodicLift.windowToLimit

/-- The two conditions of Theorem 7, with the run's objective, test lengths,
and allowed offsets explicit. Word length includes SOS. -/
def PaperTheorem7 (σ : Type) [Fintype σ] [LinearOrder σ] [Nonempty σ] : Prop :=
  ∀ f : Task σ, Causal f →
    ((∃ (M : Margins) (T : Transformer σ),
        LimitParameters .separate T ∧ (∀ w, T.ValidThrough M w) ∧ T.eval 0 = f) ↔
      Nonempty ((certifiedWindows σ).Run f) ∧
        ∀ r : (certifiedWindows σ).Run f,
          (∃ C : ℝ, ∀ n, (r.model n).regularizer ≤ C) ∧
          ∃ n₀ : ℕ, ∀ n : Stage, n₀ < n.val →
            ∀ x : Word σ, length x ≤ 2 * n.val →
              ∀ o, o + length x ≤ 3 * n.val → (r.model n).net.model.eval o x = f x)

/-- The paper's statement follows for every causal task from the equivalence
proved above for arbitrary tasks. -/
theorem paperTheorem7 : PaperTheorem7 σ := fun f _ => theorem7 f

end Huang
