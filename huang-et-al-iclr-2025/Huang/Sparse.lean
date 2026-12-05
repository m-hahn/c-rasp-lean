import Huang.LagNorms
import Huang.Periodicity

/-! A bounded-rank dyadic value matrix has only boundedly many nonzero rows,
even when its declared dimensions grow. Select a basis of its columns and
bound the number of nonzero entries in each selected column. -/
namespace Huang.Sparse
open Transformer LagLift
open scoped NNReal Matrix.L2OpNorm
noncomputable section

def support {d} (v : Vec d) := Finset.univ.filter fun i => v i ≠ 0

def rows {a b} (A : Mat a b) := Finset.univ.filter fun i => ∃ j, A i j ≠ 0

theorem support_bound {d p : ℕ} (v : Vec d) (g : ∀ i, OnGrid p (v i)) :
    ((support v).card : ℝ) ≤ (euclidean v : ℝ)^2 * (2^p : ℝ)^2 := by
  let δ : ℝ := ((2:ℝ)^p)⁻¹
  have count : ((support v).card : ℝ) * δ^2 ≤ (euclidean v : ℝ)^2 := by
    rw [euclidean_sq]
    calc
      _ = ∑ _ ∈ support v, δ^2 := by simp
      _ ≤ ∑ i ∈ support v, (v i)^2 := Finset.sum_le_sum fun i hi => (g i).square_gap (Finset.mem_filter.mp hi).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have := mul_le_mul_of_nonneg_right count (sq_nonneg ((2:ℝ)^p))
  simpa [δ, mul_assoc] using this

theorem column_cover {a b : ℕ} (A : Mat a b) :
    ∃ cols : Fin A.rank → Fin b, rows A ⊆ Finset.univ.biUnion (fun j => support (A.col (cols j))) := by
  classical
  rw [A.rank_eq_finrank_span_cols]
  obtain ⟨vec,hv,span,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range A.col)
  choose col hc using hv
  refine ⟨col,fun i hi => ?_⟩
  by_contra outside
  have zero (t) : vec t i = 0 := by
    rw [← hc t]
    by_contra hn
    exact outside (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩)
  have vanish (v : Fin a → ℝ) (hv : v ∈ Submodule.span ℝ (Set.range vec)) : v i = 0 := by
    induction hv using Submodule.span_induction with
    | mem v h => obtain ⟨t,rfl⟩ := h; exact zero t
    | zero => rfl
    | add x y _ _ hx hy => simp [Pi.add_apply, hx, hy]
    | smul c x _ hx => simp [Pi.smul_apply,hx]
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
  exact hj (vanish (A.col j) (by rw [span]; exact Submodule.subset_span (Set.mem_range_self j)))

theorem col_norm {a b : ℕ} (A : Mat a b) (j : Fin b) : euclidean (A.col j) ≤ spectral A := by
  let e := marker b j.val
  have eq : e = Pi.single j 1 := by funext i; simp [e, marker, Pi.single_apply, Fin.ext_iff]
  have eval : A.mulVec e = A.col j := by rw [eq, Matrix.mulVec_single]; simp [Matrix.col]
  calc
    _ = euclidean (A.mulVec e) := congrArg euclidean eval.symm
    _ ≤ spectral A * euclidean e := A.l2_opNNNorm_mulVec ((EuclideanSpace.equiv _ ℝ).symm _)
    _ ≤ spectral A := mul_le_of_le_one_right (zero_le _) (marker_norm ..)

theorem rows_bound {a b p : ℕ} (A : Mat a b) (g : ∀ i j, OnGrid p (A i j)) :
    ((rows A).card : ℝ) ≤ A.rank * ((spectral A : ℝ)^2 * (2^p : ℝ)^2) := by
  obtain ⟨cols,subset⟩ := column_cover A
  calc
    _ ≤ ((∑ j : Fin A.rank, (support (A.col (cols j))).card : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card subset).trans Finset.card_biUnion_le
    _ = ∑ j : Fin A.rank, ((support (A.col (cols j))).card : ℝ) := by simp
    _ ≤ ∑ _ : Fin A.rank, (spectral A : ℝ)^2 * (2^p : ℝ)^2 :=
      Finset.sum_le_sum fun j _ => (support_bound _ (fun i => g i (cols j))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show (euclidean _ : ℝ) ≤ spectral A from col_norm A (cols j)) _) (by positivity))
    _ = _ := by simp

theorem frob_rows_bound {a b p : ℕ} (A : Mat a b) (g : ∀ i j, OnGrid p (A i j)) :
    ((rows A).card : ℝ) ≤ (Transformer.frobenius A : ℝ)^2 * (2^p : ℝ)^2 := by
  let δ : ℝ := ((2:ℝ)^p)⁻¹
  have count : ((rows A).card : ℝ) * δ^2 ≤ (Transformer.frobenius A : ℝ)^2 := by
    simp only [Transformer.frobenius, NNReal.coe_mk, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc
      _ = ∑ _ ∈ rows A, δ^2 := by simp
      _ ≤ ∑ i ∈ rows A, ∑ j, (A i j)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
        exact ((g i j).square_gap hj).trans (Finset.single_le_sum (f:=fun j => (A i j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  have := mul_le_mul_of_nonneg_right count (sq_nonneg ((2:ℝ)^p))
  simpa [δ, mul_assoc] using this

end
end Huang.Sparse
