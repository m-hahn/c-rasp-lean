import Huang.WindowSupport

namespace Huang.Transformer
open Communication Sparse LagLift
open scoped NNReal Matrix.L2OpNorm
noncomputable section

theorem entry_vec {d : ℕ} (u : Vec d) (i : Fin d) : |u i| ≤ euclidean u := by
  apply (sq_le_sq₀ (abs_nonneg _) (euclidean u).property).mp
  rw [sq_abs]
  exact (Finset.single_le_sum (f:=fun i => (u i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (LagLift.euclidean_sq u).symm

theorem entry_matrix {ι : Type} [Fintype ι] {d : ℕ} (A : Matrix ι (Fin d) ℝ) (i : ι) (j : Fin d) :
    |A i j| ≤ spectral A := by
  let e := marker d j.val
  have eq : e = Pi.single j 1 := by funext i; simp [e,marker,Pi.single_apply,Fin.ext_iff]
  have entry : A.mulVec e i = A i j := by rw [eq,Matrix.mulVec_single]; simp
  let v := (EuclideanSpace.equiv ι ℝ).symm (A.mulVec e)
  have component : |A i j| ≤ ‖v‖ := by
    rw [EuclideanSpace.norm_eq]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, ← entry]
    exact (by simpa [v] using (Finset.single_le_sum (f:=fun a => (A.mulVec e a)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
  exact component.trans ((A.l2_opNorm_mulVec ((EuclideanSpace.equiv _ ℝ).symm e)).trans
    (mul_le_of_le_one_right (by positivity) (show (euclidean e : ℝ) ≤ 1 from marker_norm ..)))

theorem entry_frob {a b : ℕ} (A : Mat a b) (i j) : |A i j| ≤ frobenius A := by
  change _ ≤ Real.sqrt _
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (Finset.single_le_sum (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f:=fun a => ∑ j, (A a j)^2) (fun _ _ => by positivity) (Finset.mem_univ i))

theorem active_count {d H p K : ℕ} (L : Layer d H) (hA : ∀ i j, OnGrid p (L.A i j))
    (hb : ∀ i, OnGrid p (L.bias i)) (hB : ∀ j i, OnGrid p (L.B j i))
    (A : frobenius L.A ≤ K) (B : frobenius L.B ≤ K) (bias : euclidean L.bias ≤ K) :
    L.activeUnits.card ≤ 3*K^2*(2^p)^2 := by
  have h := L.active_bound p hA hb hB
  rw [L.total_unitEnergy, ← euclidean_sq] at h
  have square {t : ℝ≥0} (ht : t ≤ K) : (t:ℝ)^2 ≤ (K:ℝ)^2 := pow_le_pow_left₀ t.property (show (t:ℝ) ≤ K from ht) 2
  have sum : (L.activeUnits.card : ℝ) * ((2:ℝ)^p)⁻¹^2 ≤ 3*(K:ℝ)^2 := by linarith only [h,square A,square B,square bias]
  have le := mul_le_mul_of_nonneg_right sum (sq_nonneg ((2:ℝ)^p))
  simp only [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity : (2:ℝ)^p ≠ 0), one_pow, mul_one] at le
  rw [mul_pow, ← mul_assoc] at le
  exact_mod_cast le

end
end Huang.Transformer
