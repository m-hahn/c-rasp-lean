import Huang.Signals

namespace Huang.Communication
noncomputable section

open scoped BigOperators NNReal

/-- Normalized attention with the shared zero-row convention. -/
def average {ι : Type} [Fintype ι] (w : ι → ℝ≥0) (v : ι → ℝ) : ℝ :=
  (∑ i, (w i : ℝ) * v i) / ∑ i, (w i : ℝ)

theorem average_error {ι : Type} [Fintype ι] (w : ι → ℝ≥0) {v u : ι → ℝ} {e : ℝ}
    (he : 0 ≤ e) (h : ∀ i, |v i - u i| ≤ e) : |average w v - average w u| ≤ e := by
  let z := ∑ i, (w i : ℝ)
  have hz : 0 ≤ z := Finset.sum_nonneg fun _ _ => (w _).property
  by_cases zero : z = 0
  · simpa [average, ← show z = ∑ i, (w i : ℝ) from rfl, zero] using he
  rw [average, average, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg hz]
  apply (div_le_iff₀ (lt_of_le_of_ne hz (Ne.symm zero))).2
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (w i : ℝ) * e := Finset.sum_le_sum fun i _ => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ (w i : ℝ) from (w i).property)]
      exact mul_le_mul_of_nonneg_left (h i) (w i).property
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

theorem average_bound {ι : Type} [Fintype ι] (w : ι → ℝ≥0) {v : ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, |v i| ≤ C) : |average w v| ≤ C := by
  simpa [average] using average_error w (u:=fun _ => 0) hC (by simpa using h)

variable {A B : ℕ → Type}

/-- Causal masking is represented by zero weights. -/
structure Rows (A B : ℕ → Type) where
  left : ∀ n, A n → Fin (half n) → Fin (half n) → ℝ≥0
  cross : ∀ n, A n → B n → Fin (half n) → Fin (half n) → ℝ≥0
  right : ∀ n, A n → B n → Fin (half n) → Fin (half n) → ℝ≥0

def head (r : Rows A B) (v : Signal A B) : Signal A B where
  left n a i := average (r.left n a i) (v.left n a)
  right n a b i := average (Sum.elim (r.cross n a b i) (r.right n a b i))
                           (Sum.elim (v.left n a) (v.right n a b))

/-- The score margin supplies a fixed finite set of prefix key representatives.
Each right query reconstructs the exact unnormalized weights from its sketch. -/
structure GroupedRows (r : Rows A B) where
  Group : Type
  finiteGroup : Fintype Group
  group : ∀ n, A n → Fin (half n) → Group
  sketch : Sketch A
  cross : ∀ n, sketch.Msg n → B n → Fin (half n) → Group → ℝ≥0
  right : ∀ n, sketch.Msg n → B n → Fin (half n) → Fin (half n) → ℝ≥0
  cross_eq : ∀ n a b i j, cross n (sketch.send n a) b i (group n a j) = r.cross n a b i j
  right_eq : ∀ n a b i j, right n (sketch.send n a) b i j = r.right n a b i j

attribute [instance] GroupedRows.finiteGroup

private def fiber {ι G : Type} [Fintype ι] [DecidableEq G] (g : ι → G) (s : G) :=
  Finset.univ.filter (fun i => g i = s)

private def mean {ι : Type} (s : Finset ι) (v : ι → ℝ) := (∑ i ∈ s, v i) / s.card

private theorem card_mul_mean {ι : Type} (s : Finset ι) (v : ι → ℝ) :
    (s.card : ℝ) * mean s v = ∑ i ∈ s, v i := by
  by_cases hs : s = ∅
  · simp [hs, mean]
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  unfold mean; field_simp

private theorem mean_bound {ι : Type} (s : Finset ι) (v : ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (bounds : ∀ i, |v i| ≤ C) : |mean s v| ≤ C := by
  classical
  simpa [average, mean, Finset.sum_attach] using average_bound (ι:={i // i ∈ s}) (fun _ => 1)
    (v:=fun i => v i.val) hc (fun i => bounds i.val)

private theorem grouped_average {ι G J : Type} [Fintype ι] [Fintype G] [DecidableEq G] [Fintype J]
    (g : ι → G) (w : G → ℝ≥0) (z : J → ℝ≥0) (v : ι → ℝ) (u : J → ℝ) :
    average (Sum.elim (fun s => ((fiber g s).card : ℝ≥0) * w s) z)
      (Sum.elim (fun s => mean (fiber g s) v) u) =
    average (Sum.elim (fun i => w (g i)) z) (Sum.elim v u) := by
  have regroup (x : ι → ℝ) : ∑ s, (w s : ℝ) * ∑ i ∈ fiber g s, x i =
      ∑ i, (w (g i) : ℝ) * x i := by
    rw [← Finset.sum_fiberwise Finset.univ g (fun i => (w (g i) : ℝ) * x i)]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  unfold average
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, NNReal.coe_mul, NNReal.coe_natCast]
  congr 2
  · convert regroup v using 1
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_right_comm, card_mul_mean, mul_comm]
  · simpa [mul_comm] using regroup (fun _ => 1)

private def countSketch {G : Type} [DecidableEq G] (g : ∀ n, A n → Fin (half n) → G) (s : G) :
    Sketch A where
  Msg n := Fin (half n + 1)
  finiteMsg _ := inferInstance
  send n a := ⟨(fiber (g n a) s).card, Nat.lt_succ_of_le (by simpa using
    (Finset.card_le_univ (fiber (g n a) s)))⟩
  degree := 2
  size n := by simp [half]; nlinarith

theorem controlled_head {r : Rows A B} (rows : GroupedRows r) {v : Signal A B} (hv : Controlled v) :
    Controlled (head r v) := by
  classical
  obtain ⟨C, hL, hR⟩ := hv.bounded
  refine ⟨⟨C, fun n a i => average_bound _ (Nat.cast_nonneg _) (hL n a),
    fun n a b i => average_bound _ (Nat.cast_nonneg _) (fun j => by
      cases j with | inl j => exact hL n a j | inr j => exact hR n a b j)⟩, ?_⟩
  intro k
  obtain ⟨e⟩ := hv.approx k
  let μ := fun n a s => mean (fiber (rows.group n a) s) (v.left n a)
  let packets := Sketch.family (fun s => (countSketch rows.group s).pair
    (quantizedSketch C k (fun n a => μ n a s)))
  let sk := rows.sketch.pair (packets.pair e.sketch)
  refine ⟨sk, fun n msg b i => average
    (Sum.elim (fun s => ((msg.2.1 s).1.val : ℝ≥0) * rows.cross n msg.1 b i s)
              (rows.right n msg.1 b i))
    (Sum.elim (fun s => restore C k n (msg.2.1 s).2) (e.read n msg.2.2 b)), ?_⟩
  intro n a b i
  let w := rows.cross n (rows.sketch.send n a) b i
  let z := rows.right n (rows.sketch.send n a) b i
  change |average _ _ - average _ _| ≤ _
  simp only [sk, Sketch.pair, packets, Sketch.family, countSketch, quantizedSketch]
  have hl : r.cross n a b i = fun j => w (rows.group n a j) := funext fun j => (rows.cross_eq n a b i j).symm
  have hr : r.right n a b i = z := funext fun j => (rows.right_eq n a b i j).symm
  rw [hl, hr]
  rw [← grouped_average (rows.group n a) w z (v.left n a) (v.right n a b)]
  apply average_error _ (unitError_pos k n).le
  intro j
  cases j with
  | inl s => exact quantize_error (mean_bound _ _ (Nat.cast_nonneg C) (hL n a))
  | inr j => exact e.error n a b j

end
end Huang.Communication
