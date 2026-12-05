import Huang.Model

namespace Huang
open Communication
noncomputable section

structure Margins where
  η : ℝ
  c : ℝ
  k : ℕ
  η_pos : 0 < η
  η_le : η ≤ 1/2
  c_pos : 0 < c
  c_le : c ≤ 1/4
  k_pos : 1 ≤ k

def Margins.decision (M : Margins) (m : ℕ) := M.c / (m : ℝ)^M.k

theorem Margins.accuracy (M : Margins) : ∃ p, ∀ n, 2 * unitError p n < M.decision (2 * half n) := by
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (2 * (2:ℝ)^M.k / M.c) (by norm_num : (1:ℝ) < 2)
  refine ⟨M.k + t, fun n => ?_⟩
  have hn : (2:ℝ) ≤ half n := by simp [half]
  have h := (div_lt_iff₀ M.c_pos).mp (ht.trans_le (pow_le_pow_left₀ (by norm_num) hn t))
  rw [unitError, decision, Nat.cast_mul, Nat.cast_ofNat, mul_pow, pow_add, ← div_eq_mul_inv,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have pos : 0 < (half n : ℝ)^M.k := by positivity
  nlinarith [mul_lt_mul_of_pos_right h pos]

namespace Expr

variable {σ : Type}

/-- Check a predicate at every node of the finite expression, including all
key and query coordinates. -/
def All (P : Expr σ → Prop) : Expr σ → Prop
  | e@(.input ..) | e@(.const ..) => P e
  | e@(.add x y) => P e ∧ All P x ∧ All P y
  | e@(.scale _ x) | e@(.relu x) | e@(.step x) => P e ∧ All P x
  | e@(.att _ K Q v) => P e ∧ (∀ t, All P (K t)) ∧ (∀ t, All P (Q t)) ∧ All P v

/-- Conditions on one nonlinear operation, evaluated on the *exact* model. -/
def marginAt {l r : ℕ} (M : Margins) (x : Fin l → Option σ) (y : Fin r → Option σ) : Expr σ → Prop
  | .step s =>
    (∀ i, M.decision (l+r) ≤ |s.left (l+r) 0 x i|) ∧
    (∀ i, M.decision (l+r) ≤ |s.right 0 x y i|)
  | .att h K Q _ =>
    let stable := HeadSpec.AwayFromBoundaries h.precision M.η
    (∀ i j : Fin l, j ≤ i → stable
      (dot (fun t => (K t).left (l+r) 0 x j) (fun t => (Q t).left (l+r) 0 x i) + h.position (i.val-j.val))) ∧
    (∀ (i : Fin r) (j : Fin l), stable
      (dot (fun t => (K t).left (l+r) 0 x j) (fun t => (Q t).right 0 x y i) + h.position (l+i.val-j.val))) ∧
    (∀ i j : Fin r, j ≤ i → stable
      (dot (fun t => (K t).right 0 x y j) (fun t => (Q t).right 0 x y i) + h.position (i.val-j.val)))
  | _ => True

def inputCondition (P : (Option σ → ℝ) → (ℕ → ℝ) → Prop) : Expr σ → Prop
  | .input tok pos => P tok pos
  | _ => True

def boundedInput : Expr σ → Prop := inputCondition (fun tok pos => ∃ C : ℕ, ∀ a i, |tok a + pos i| ≤ C)

end Expr

/-- An admissible split contains SOS exactly at absolute position zero. -/
def ValidSplit {σ : Type} {l r : ℕ} (x : Fin l → Option σ) (y : Fin r → Option σ) :=
  (∀ i, x i = none ↔ i.val = 0) ∧ (∀ j, y j = none ↔ l+j.val = 0)

def outputGap {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ] (gap : ℝ) (s : σ → ℝ) :=
  ∀ t, t ≠ winner s → gap ≤ s (winner s) - s t

def Transformer.ValidThrough {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ]
    (T : Transformer σ) (M : Margins) (w : ℕ) :=
  ∀ l r, 0 < l+r → l+r ≤ w → ∀ (x : Fin l → Option σ) (y : Fin r → Option σ), ValidSplit x y →
    (∀ s, (T.scores s).All (Expr.marginAt M x y)) ∧
    (∀ i, outputGap (M.decision (l+r)) (fun s => (T.scores s).left (l+r) 0 x i)) ∧
    (∀ i, outputGap (M.decision (l+r)) (fun s => (T.scores s).right 0 x y i))

namespace Transformer
variable {σ : Type}

variable {P : (Option σ → ℝ) → (ℕ → ℝ) → Prop}

private theorem inputs_linear {d} (v : Vec d) (x : Fin d → Expr σ) (hx : ∀ i, (x i).All (Expr.inputCondition P)) :
    (linear v x).All (Expr.inputCondition P) := by
  unfold linear
  induction List.finRange d with
  | nil => trivial
  | cons j js ih => exact ⟨trivial, ⟨trivial, hx j⟩, ih⟩

private theorem inputs_layer {d H} (L : Layer d H) (x : Fin d → Expr σ) (hx : ∀ i, (x i).All (Expr.inputCondition P)) :
    ∀ i, (layer L x i).All (Expr.inputCondition P) := by
  unfold layer
  intro i
  dsimp only
  have res (i : Fin d) : Expr.All (Expr.inputCondition P) ((List.finRange H).foldr
      (fun h acc => let a := L.heads h
                    Expr.add (.att a.spec (fun j => linear (a.key j) x) (fun j => linear (a.query j) x)
                       (linear (a.value i) x)) acc) (x i)) := by
    induction List.finRange H with
    | nil => exact hx i
    | cons h hs ih =>
      exact ⟨trivial, ⟨trivial, fun _ => inputs_linear _ _ hx, fun _ => inputs_linear _ _ hx,
        inputs_linear _ _ hx⟩, ih⟩
  refine ⟨trivial, res i, inputs_linear _ _ (fun j => ?_)⟩
  cases L.activation j <;> exact ⟨trivial, trivial, trivial, inputs_linear _ _ res⟩

theorem scores_inherit_inputs (T : Transformer σ)
    (inputs : ∀ i, P (fun t => T.embed t i) (fun j => T.position j i)) :
    ∀ s, (T.scores s).All (Expr.inputCondition P) := by
  intro s
  apply inputs_linear
  have fold (ls : List (Layer T.width T.heads)) (v : Fin T.width → Expr σ) (hv : ∀ i, (v i).All (Expr.inputCondition P)) :
      ∀ i, ((ls.foldl (fun x L => layer L x) v) i).All (Expr.inputCondition P) := by
    induction ls generalizing v with
    | nil => exact hv
    | cons L ls ih => exact ih _ (inputs_layer L _ hv)
  exact fold _ _ inputs

theorem position_mod (T : Transformer σ) (p : ℕ+) (hp : ∀ i, T.position (i+p.val) = T.position i)
    (j : ℕ) : T.position j = T.position (j%p.val) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < p.val
    · rw [Nat.mod_eq_of_lt hj]
    · have hlt : j-p.val < j := Nat.sub_lt (lt_of_lt_of_le p.property (Nat.le_of_not_gt hj)) p.property
      have eq := hp (j-p.val)
      rw [Nat.sub_add_cancel (by omega)] at eq
      calc T.position j = T.position (j-p.val) := eq
           _ = _ := (ih _ hlt).trans (congrArg T.position (Nat.mod_eq_sub_mod (Nat.le_of_not_gt hj)).symm)

theorem bounded_scores [Fintype σ] (T : Transformer σ) (periodic : T.Periodic) :
    ∀ s, (T.scores s).All Expr.boundedInput := by
  classical
  obtain ⟨p, hp⟩ := periodic
  have modPos := T.position_mod p hp
  have init (i : Fin T.width) : Expr.All Expr.boundedInput
      (.input (fun t => T.embed t i) (fun j => T.position j i)) := by
    let size (a : Option σ × Fin p.val) := ⌈|T.embed a.1 i + T.position a.2 i|⌉₊
    refine ⟨∑ a, size a, fun a j => ?_⟩
    dsimp only
    rw [modPos j]
    let t : Option σ × Fin p.val := (a, ⟨j%p.val, Nat.mod_lt _ p.property⟩)
    exact (Nat.le_ceil _).trans (by exact_mod_cast
      (Finset.single_le_sum (f:=size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)))
  exact T.scores_inherit_inputs (P:=fun tok pos => ∃ C : ℕ, ∀ a i, |tok a + pos i| ≤ C) init

end Transformer
end
end Huang
