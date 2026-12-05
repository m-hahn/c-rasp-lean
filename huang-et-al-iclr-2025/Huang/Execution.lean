import Huang.Margins

/-! A position-indexed evaluation of the matrix computation. The equivalence
with both halves of the expression evaluator lets matrix simulations transport
the margins of every visited gate and attention score. -/

namespace Huang
open Communication
open scoped NNReal
noncomputable section

structure Context (σ P : Type) where
  size : ℕ
  index : P → ℕ
  token : P → Option σ

namespace Context
variable {σ P : Type} [Fintype P]
variable (c : Context σ P)

def score {d} (h : HeadSpec) (k q : Fin d → P → ℝ) (i j : P) :=
  dot (fun a => k a j) (fun a => q a i) + h.position (c.index i-c.index j)

def weights (p : ℕ) (s : P → P → ℝ) (i j : P) : ℝ≥0 :=
  if c.index j ≤ c.index i then expWeight p c.size (s i j) else 0

def eval (c : Context σ P) (o : ℕ) : Expr σ → P → ℝ
  | .input t p, i => t (c.token i) + p (o+c.index i)
  | .const z, _ => z
  | .add x y, i => c.eval o x i + c.eval o y i
  | .scale z x, i => z * c.eval o x i
  | .relu x, i => max 0 (c.eval o x i)
  | .step x, i => if 0 < c.eval o x i then 1 else 0
  | .att h k q v, i => average (c.weights h.precision (c.score h (fun a => c.eval o (k a))
      (fun a => c.eval o (q a))) i) (c.eval o v)

def split {l r : ℕ} (x : Fin l → Option σ) (y : Fin r → Option σ) : Context σ (Fin l ⊕ Fin r) :=
  ⟨l+r, Sum.elim Fin.val (fun i => l+i.val), Sum.elim x y⟩

@[simp] theorem split_index {l r : ℕ} (x : Fin l → Option σ) (y : Fin r → Option σ) :
    (split x y).index = Sum.elim Fin.val (fun j => l+j.val) := rfl
@[simp] theorem split_size {l r : ℕ} (x : Fin l → Option σ) (y : Fin r → Option σ) :
    (split x y).size = l+r := rfl

theorem eval_split {l r : ℕ} (x : Fin l → Option σ) (y : Fin r → Option σ) (o : ℕ) (e : Expr σ) :
    (split x y).eval o e = Sum.elim (e.left (l+r) o x) (e.right o x y) := by
  induction e with
  | input | const => funext i; cases i <;> rfl
  | add s t hs ht =>
    funext i; cases i <;> simp [eval, Expr.left, Expr.right, hs, ht]
  | scale z s hs | step s hs | relu s hs =>
    funext i; cases i <;> simp [eval, Expr.left, Expr.right, hs]
  | att h k q v hk hq hv =>
    funext i
    cases i with
    | inl i =>
      have outside (j : Fin r) : ¬ l + j.val ≤ i.val := by have := i.isLt; omega
      simp only [eval, hk, hq, hv, Expr.left, Sum.elim_inl, weights, score, split_index, split_size,
        average, Fintype.sum_sum_type, Sum.elim_inr, if_neg (outside _), NNReal.coe_zero,
        zero_mul, Finset.sum_const_zero, add_zero, Fin.le_def]
    | inr i =>
      have cross (j : Fin l) : j.val ≤ l+i.val := by have := j.isLt; omega
      simp only [eval, hk, hq, hv, Expr.right, weights, score, split_index, split_size, Sum.elim_inl, Sum.elim_inr,
        average, Fintype.sum_sum_type, if_pos (cross _), Nat.add_le_add_iff_left,
        Nat.add_sub_add_left, Fin.le_def]

def nodeMargin (M : Margins) (o : ℕ) : Expr σ → Prop
  | .step x => ∀ i, M.decision c.size ≤ |c.eval o x i|
  | .att h k q _ => ∀ i j, c.index j ≤ c.index i →
      HeadSpec.AwayFromBoundaries h.precision M.η
        (c.score h (fun a => c.eval o (k a)) (fun a => c.eval o (q a)) i j)
  | _ => True

theorem margin_split {l r : ℕ} (x : Fin l → Option σ) (y : Fin r → Option σ) (M : Margins) (e : Expr σ) :
    (split x y).nodeMargin M 0 e ↔ Expr.marginAt M x y e := by
  cases e <;> try rfl
  case step z =>
    simp only [nodeMargin, Expr.marginAt, eval_split, Sum.forall, Sum.elim_inl, Sum.elim_inr, split_size]
  case att d h k q v =>
    have cross (i : Fin r) (j : Fin l) : j.val ≤ l+i.val := by have := j.isLt; omega
    have outside (i : Fin l) (j : Fin r) : ¬ l+j.val ≤ i.val := by have := i.isLt; omega
    simp only [nodeMargin, Expr.marginAt, score, eval_split, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      split_index, split_size, Fin.le_def, forall_and, Nat.add_le_add_iff_left, Nat.add_sub_add_left]
    constructor
    · rintro ⟨⟨ll, lr⟩, _, rr⟩
      exact ⟨ll, fun i j => lr i j (cross i j), rr⟩
    · rintro ⟨ll, lr, rr⟩
      exact ⟨⟨ll, fun i j _ => lr i j⟩, fun i j ij => (outside i j ij).elim, rr⟩

theorem eval_linear {d} (o : ℕ) (u : Vec d) (x : Fin d → Expr σ) (i : P) :
    c.eval o (Transformer.linear u x) i = dot u (fun j => c.eval o (x j) i) := by
  have aux (js : List (Fin d)) : c.eval o (js.foldr (fun j acc => .add (.scale (u j) (x j)) acc) (.const 0)) i =
      (js.map (fun j => u j * c.eval o (x j) i)).sum := by
    induction js with
    | nil => rfl
    | cons j js ih => simpa [eval] using congrArg (u j * c.eval o (x j) i + ·) ih
  rw [Transformer.linear, aux, dot, ← List.ofFn_eq_map, List.sum_ofFn]

end Context

theorem Expr.all_congr {σ : Type} {p q : Expr σ → Prop} (hq : ∀ e, p e ↔ q e) (e : Expr σ) :
    e.All p ↔ e.All q := by
  induction e with
  | input | const => exact hq _
  | add x y ix iy => simp only [All, hq, ix, iy]
  | scale _ x ih | relu x ih | step x ih => simp only [All, hq, ih]
  | att h k q v ik iq iv => simp only [All, hq, ik, iq, iv]

end
end Huang
