import Huang.Margins
import Huang.Split

namespace Huang
open Communication
noncomputable section

namespace Communication

abbrev Prefix (σ : Type) (n) := Fin (half n - 1) → σ
abbrev Suffix (σ : Type) (n) := Fin (half n) → σ

def signal {σ : Type} (e : Expr σ) : Signal (Prefix σ) (Suffix σ) where
  left n a := e.left (half n + half n) 0 (prefixToken a)
  right _ a b := e.right 0 (prefixToken a) (some ∘ b)

private theorem controlled_expr {σ : Type} (e : Expr σ) (M : Margins)
    (bounds : e.All Expr.boundedInput)
    (safe : ∀ n (a : Prefix σ n) (b : Suffix σ n),
      e.All (Expr.marginAt M (prefixToken (N:=half n) a) (some ∘ b))) : Controlled (signal e) := by
  induction e with
  | input token pos =>
    obtain ⟨C, hC⟩ := bounds
    exact Signal.controlled_local (C:=C) (fun _ _ _ => hC _ _) (fun _ _ _ => hC _ _)
  | const c => exact Signal.controlled_const c
  | add x y ix iy =>
    exact Signal.controlled_add (ix bounds.2.1 (fun n a b => (safe n a b).2.1))
      (iy bounds.2.2 (fun n a b => (safe n a b).2.2))
  | scale c x ih => exact Signal.controlled_scale c (ih bounds.2 (fun n a b => (safe n a b).2))
  | relu x ih => exact Signal.controlled_relu (ih bounds.2 (fun n a b => (safe n a b).2))
  | step x ih =>
    obtain ⟨p, hp⟩ := M.accuracy
    apply Signal.controlled_step (ih bounds.2 (fun n a b => (safe n a b).2)) p
    intro n a b i
    have hg := (safe n a b).1.2 i
    have hh := hp n
    simp only [two_mul] at hh
    exact lt_of_lt_of_le (by linarith [unitError_pos p n] : unitError p n < M.decision _) hg
  | att h K Q v ik iq iv =>
    let keys := fun t => signal (K t)
    let queries := fun t => signal (Q t)
    have hk (t) := ik t (bounds.2.1 t) (fun n a b => (safe n a b).2.1 t)
    have hq (t) := iq t (bounds.2.2.1 t) (fun n a b => (safe n a b).2.2.1 t)
    have margin : h.ScoreMargin keys queries := by
      refine ⟨M.η / 2^h.precision, div_pos M.η_pos (by positivity), fun n a b i j => ?_⟩
      exact ⟨((safe n a b).1.2.1 i j).stable, fun hj => ((safe n a b).1.2.2 i j hj).stable⟩
    obtain ⟨rows⟩ := h.grouped keys queries hk hq margin
    have result := controlled_head rows (iv bounds.2.2.2 (fun n a b => (safe n a b).2.2.2))
    convert result using 1
    ext <;> simp [signal, Expr.left, Expr.right, head, HeadSpec.rows, HeadSpec.crossScore,
      HeadSpec.rightScore, keys, queries, two_mul]

private theorem prefix_valid {σ : Type} (n) (a : Prefix σ n) (b : Suffix σ n) :
    ValidSplit (prefixToken (N:=half n) a) (some ∘ b) := by
  constructor
  · intro j; simp [prefixToken]
  · intro j; simp [half]

private theorem same_winner {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ]
    (s t : σ → ℝ) {e g : ℝ} (gap : outputGap g s) (h : 2*e < g) (ht : ∀ a, |t a-s a| ≤ e) :
    winner t = winner s := by
  by_contra ne
  have := gap _ ne
  have := winner_max t (winner s)
  linarith [(abs_le.mp (ht (winner s))).1, (abs_le.mp (ht (winner t))).2]

end Communication

/-- Theorem 12. For a fixed periodic, local Limit Transformer with the paper's
attention, gate, and output margins, Alice sends one bit vector depending only
on her prefix. Bob recovers every discrete output in his half at offset zero. -/
theorem theorem12 {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ]
    (T : Transformer σ) (periodic : T.Periodic) (M : Margins) (valid : ∀ m, T.ValidThrough M m) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N →
      ∃ (send : (Fin (N-1) → σ) → BitVec (C * Nat.log2 N))
        (receive : BitVec (C * Nat.log2 N) → (Fin N → σ) → Fin N → σ),
        ∀ a b i, receive (send a) b i = T.eval 0 (joined a b) (suffixPosition a b i) := by
  simp_rw [← predictRight_eq_eval]
  classical
  have ok n (a : Prefix σ n) (b : Suffix σ n) := valid _ (half n) (half n)
    (by unfold half; omega) le_rfl _ _ (prefix_valid n a b)
  obtain ⟨p, hp⟩ := M.accuracy
  let estimate (s : σ) := Classical.choice ((controlled_expr (T.scores s) M (T.bounded_scores periodic s)
    (fun n a b => (ok n a b).1 s)).approx p)
  let summary := Sketch.family (fun s => (estimate s).sketch)
  refine ⟨2 * summary.degree, fun N hN => ?_⟩
  match N with
  | 0 => omega
  | 1 =>
    exact ⟨fun _ => 0, fun _ b i => predictRight T 1 (fun j => Fin.elim0 j) b i,
      fun a b i => congrArg (fun z => predictRight T 1 z b i) (funext fun j => Fin.elim0 j)⟩
  | n+2 =>
    obtain ⟨enc⟩ := summary.bits n
    let enc' := enc.toFun
    have nonempty : Nonempty (summary.Msg n) := ⟨summary.send n (fun _ => Classical.arbitrary σ)⟩
    let unpack := Function.invFun enc'
    refine ⟨fun a => enc' (summary.send n a), fun bits b i =>
      winner (fun s => (estimate s).read n (unpack bits s) b i), fun a b i => ?_⟩
    dsimp only
    rw [show unpack (enc' (summary.send n a)) = summary.send n a from
      Function.leftInverse_invFun enc.injective _]
    apply same_winner _ _ ((ok n a b).2.2 i)
    · simpa [two_mul] using hp n
    · exact fun s => (estimate s).error n a b i

end
end Huang
