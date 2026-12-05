import Huang.Attention
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Huang.Communication
noncomputable section

open scoped NNReal

/-- Nearest dyadic rounding, with upper ties. -/
def gridIndex (p : ℕ) (s : ℝ) : ℤ := ⌊s * 2^p + 1/2⌋

def gridValue (p : ℕ) (s : ℝ) : ℝ := (gridIndex p s : ℝ) / 2^p

/-- A common power-of-two factor in all exponentials cancels during
normalization. We use their nonnegative integer numerators as weights. -/
def expWeight (p m : ℕ) (s : ℝ) : ℝ≥0 :=
  (⌊((m : ℝ) ^ gridValue p s) * 2^p + 1/2⌋₊ : ℕ)

def dot {d : ℕ} (x y : Fin d → ℝ) := ∑ t, x t * y t

structure HeadSpec where
  precision : ℕ
  position : ℕ → ℝ
  radius : ℕ
  local' : ∀ l, radius ≤ l → position l = 0

variable {A B : ℕ → Type} {d : ℕ}

namespace HeadSpec

variable (h : HeadSpec) (K Q : Fin d → Signal A B)

def crossScore (n : ℕ) (a : A n) (b : B n) (i j : Fin (half n)) :=
  dot (fun t => (K t).left n a j) (fun t => (Q t).right n a b i) +
    h.position (half n + i.val - j.val)

def rightScore (n : ℕ) (a : A n) (b : B n) (i j : Fin (half n)) :=
  dot (fun t => (K t).right n a b j) (fun t => (Q t).right n a b i) + h.position (i.val-j.val)

/-- Only causal scores are rounded. -/
def rows : Rows A B where
  left n a i j := if j ≤ i then expWeight h.precision (2 * half n)
    (dot (fun t => (K t).left n a j) (fun t => (Q t).left n a i) + h.position (i.val-j.val)) else 0
  cross n a b i j := expWeight h.precision (2 * half n) (h.crossScore K Q n a b i j)
  right n a b i j := if j ≤ i then expWeight h.precision (2 * half n)
    (h.rightScore K Q n a b i j) else 0

/-- A score in the interior of a rounding cell has a neighborhood with
constant rounded index. A common neighborhood is the attention margin. -/
def StableAt (p : ℕ) (γ s : ℝ) := ∀ u, |u-s| < γ → gridIndex p u = gridIndex p s

/-- The manuscript measures the attention margin in units of one grid step. -/
def AwayFromBoundaries (p : ℕ) (η s : ℝ) :=
  ∀ z : ℤ, η ≤ |s * 2^p - ((z : ℝ) + 1/2)|

theorem AwayFromBoundaries.stable {p η s} (h : AwayFromBoundaries p η s) :
    StableAt p (η / 2^p) s := by
  intro u hu
  let z := gridIndex p s
  have bounds : (z : ℝ) ≤ s * 2^p + 1/2 ∧ s * 2^p + 1/2 < (z : ℝ) + 1 :=
    Int.floor_eq_iff.mp rfl
  have low := h (z-1)
  have high := h z
  push_cast at low
  rw [abs_of_nonneg (by linarith : 0 ≤ s * 2^p - ((z:ℝ)-1+1/2))] at low
  rw [abs_of_nonpos (by linarith : s * 2^p - ((z:ℝ)+1/2) ≤ 0)] at high
  have change := (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^p)).mp hu
  rw [← abs_of_pos (by positivity : 0 < (2:ℝ)^p), ← abs_mul, sub_mul, abs_lt] at change
  apply Int.floor_eq_iff.mpr
  change (z : ℝ) ≤ _ ∧ _ < (z : ℝ) + 1
  constructor <;> linarith

def ScoreMargin : Prop := ∃ γ : ℝ, 0 < γ ∧ ∀ n a b i j,
  StableAt h.precision γ (h.crossScore K Q n a b i j) ∧
  (j ≤ i → StableAt h.precision γ (h.rightScore K Q n a b i j))

private theorem dot_error {x y x' y' : Fin d → ℝ} {C e : ℝ} (hc : 0 ≤ C) (he : e ≤ 1)
    (hx : ∀ t, |x t| ≤ C) (hy : ∀ t, |y t| ≤ C)
    (ex : ∀ t, |x' t - x t| ≤ e) (ey : ∀ t, |y' t - y t| ≤ e) :
    |dot x' y' - dot x y| ≤ (d * (2*C+1)) * e := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, (2*C+1)*e := Finset.sum_le_sum fun t _ => by
      have hy' : |y' t| ≤ C+1 := by
        calc |y' t| = |(y' t-y t) + y t| := by ring_nf
             _ ≤ _ := abs_add_le _ _
             _ ≤ _ := by linarith [ey t, hy t]
      rw [show x' t*y' t-x t*y t = (x' t-x t)*y' t + x t*(y' t-y t) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      have h₁ := mul_le_mul (ex t) hy' (abs_nonneg _) ((abs_nonneg _).trans (ex t))
      have h₂ := mul_le_mul (hx t) (ey t) (abs_nonneg _) hc
      linarith
    _ = _ := by simp; ring

private theorem fixed_accuracy {γ M : ℝ} (hg : 0 < γ) :
    ∃ t, ∀ n, unitError t n ≤ 1 ∧ M * unitError t n < γ := by
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (M / γ + 1) (by norm_num : (1:ℝ) < 2)
  refine ⟨t, fun n => ?_⟩
  have hn : (2:ℝ) ≤ half n := by simp [half]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn t
  have hp' : (1:ℝ) ≤ (half n : ℝ)^t := one_le_pow₀ (by linarith)
  unfold unitError
  constructor
  · exact inv_le_one_of_one_le₀ hp'
  · rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hg).mp (show M / γ < (half n : ℝ)^t by linarith)
    linarith

private theorem unitError_le_fixed (t n) : unitError t n ≤ unitError t 0 := by
  apply inv_anti₀ (by unfold half; positivity)
  exact pow_le_pow_left₀ (by norm_num [half]) (by simp [half]) _

private theorem weight_eq {p m} {u s : ℝ} (eq : gridIndex p u = gridIndex p s) :
    expWeight p m u = expWeight p m s := by simp only [expWeight, gridValue, eq]

theorem grouped (hk : ∀ t, Controlled (K t)) (hq : ∀ t, Controlled (Q t))
    (margin : h.ScoreMargin K Q) : Nonempty (GroupedRows (h.rows K Q)) := by
  classical
  choose ck kl kr using fun t => (hk t).bounded
  choose cq _ qr using fun t => (hq t).bounded
  let C := (∑ t, ck t) + ∑ t, cq t
  have keyBound (t) : ck t ≤ C := (Finset.single_le_sum (f:=ck) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans
    (Nat.le_add_right ..)
  have queryBound (t) : cq t ≤ C := (Finset.single_le_sum (f:=cq) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans
    (Nat.le_add_left ..)
  obtain ⟨γ, hg, safe⟩ := margin
  let M : ℝ := d * (2*(C:ℝ)+1)
  obtain ⟨p, hp⟩ := fixed_accuracy (M:=M) hg
  let eK (t) := Classical.choice ((hk t).approx p)
  let eQ (t) := Classical.choice ((hq t).approx p)
  let sk := (Sketch.family (fun t => (eK t).sketch)).pair (Sketch.family (fun t => (eQ t).sketch))
  let Index := Fin ((2*C+1)*half 0^p+1)
  let Group := (Fin d → Index) × Fin (h.radius+1)
  let group (n) (a : A n) (j : Fin (half n)) : Group :=
    (fun t => quantize C p 0 ((K t).left n a j),
     ⟨min (half n - 1 - j.val) h.radius, Nat.lt_succ_of_le (min_le_right ..)⟩)
  let query (n) (msg : sk.Msg n) b i t := (eQ t).read n (msg.2 t) b i
  let key (n) (msg : sk.Msg n) b j t := (eK t).read n (msg.1 t) b j
  refine ⟨Group, inferInstance, group, sk,
    fun n msg b i g => expWeight h.precision (2*half n)
      (dot (fun t => restore C p 0 (g.1 t)) (query n msg b i) + h.position (g.2.val+i.val+1)),
    fun n msg b i j => if j ≤ i then expWeight h.precision (2*half n)
      (dot (key n msg b j) (query n msg b i) + h.position (i.val-j.val)) else 0, ?_, ?_⟩
  · intro n a b i j
    have posEq : h.position ((group n a j).2.val+i.val+1) = h.position (half n+i.val-j.val) := by
      change h.position (min _ _ + _ + 1) = _
      have hj := j.isLt
      by_cases near : half n-1-j.val ≤ h.radius
      · rw [min_eq_left near]; congr 1; omega
      · rw [min_eq_right (by omega), h.local' _ (by omega), h.local' _ (by omega)]
    apply weight_eq
    apply (safe n a b i j).1
    rw [posEq, crossScore, add_sub_add_right_eq_sub]
    apply lt_of_le_of_lt _ (hp 0).2
    apply dot_error (Nat.cast_nonneg C) (hp 0).1
    · exact fun t => (kl t n a j).trans (by exact_mod_cast keyBound t)
    · exact fun t => (qr t n a b i).trans (by exact_mod_cast queryBound t)
    · exact fun t => quantize_error ((kl t n a j).trans (by exact_mod_cast keyBound t))
    · exact fun t => ((eQ t).error n a b i).trans (unitError_le_fixed p n)
  · intro n a b i j
    by_cases hj : j ≤ i
    · simp only [rows, if_pos hj]
      apply weight_eq
      apply (safe n a b i j).2 hj
      rw [rightScore, add_sub_add_right_eq_sub]
      apply lt_of_le_of_lt _ (hp n).2
      apply dot_error (Nat.cast_nonneg C) (hp n).1
      · exact fun t => (kr t n a b j).trans (by exact_mod_cast keyBound t)
      · exact fun t => (qr t n a b i).trans (by exact_mod_cast queryBound t)
      · exact fun t => (eK t).error n a b j
      · exact fun t => (eQ t).error n a b i
    · simp [rows, hj]

end HeadSpec
end
end Huang.Communication
