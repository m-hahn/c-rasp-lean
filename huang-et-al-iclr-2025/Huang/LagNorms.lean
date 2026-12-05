import Huang.LagParameters

namespace Huang.LagLift
open Transformer
open scoped Matrix.L2OpNorm NNReal
noncomputable section

theorem euclidean_sq {d : ℕ} (u : Vec d) : (euclidean u : ℝ)^2 = ∑ i, u i ^ 2 := by
  change ‖(EuclideanSpace.equiv (Fin d) ℝ).symm u‖^2 = _
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp

theorem append_sq {d w : ℕ} (u : Vec d) (v : Vec w) :
    (euclidean (Fin.append u v) : ℝ)^2 = (euclidean u : ℝ)^2 + (euclidean v : ℝ)^2 := by
  simp only [euclidean_sq, Fin.sum_univ_add (a:=d) (b:=w), Fin.append_left, Fin.append_right]

theorem append_le {d w : ℕ} (u : Vec d) (v : Vec w) :
    euclidean (Fin.append u v) ≤ euclidean u + euclidean v := by
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_add]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [append_sq]
  rw [add_sq]
  exact add_le_add_right (le_add_of_nonneg_right (by positivity)) _

theorem block_norm {a b d e} (A : Mat a b) (B : Mat d e) :
    spectral (block A B) ≤ spectral A + spectral B := by
  apply NNReal.coe_le_coe.mp
  change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (block A B))‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let u : Vec b := fun i => x (i.castAdd e)
  let v : Vec e := fun i => x (i.natAdd b)
  have ex : Fin.append u v = (fun i => x i) := Fin.append_castAdd_natAdd
  have sq := append_sq u v
  have small {s t : ℝ≥0} (hs : (s:ℝ)^2 ≤ (t:ℝ)^2) : s ≤ t :=
    NNReal.coe_le_coe.mp ((sq_le_sq₀ s.property t.property).mp hs)
  have hu : euclidean u ≤ euclidean (Fin.append u v) := small (by nlinarith [sq, sq_nonneg (euclidean v : ℝ)])
  have hv : euclidean v ≤ euclidean (Fin.append u v) := small (by nlinarith [sq, sq_nonneg (euclidean u : ℝ)])
  change (euclidean ((block A B).mulVec (fun i => x i)) : ℝ) ≤
    ((spectral A + spectral B : ℝ≥0) : ℝ) * (euclidean (fun i => x i) : ℝ)
  rw [← ex, block_mul]
  change euclidean (Fin.append (A.mulVec u) (B.mulVec v)) ≤ (spectral A + spectral B) * euclidean (Fin.append u v)
  rw [add_mul]
  apply (append_le _ _).trans
  exact add_le_add ((A.l2_opNNNorm_mulVec ((EuclideanSpace.equiv _ ℝ).symm u)).trans
      (mul_le_mul_left' hu _))
    ((B.l2_opNNNorm_mulVec ((EuclideanSpace.equiv _ ℝ).symm v)).trans (mul_le_mul_left' hv _))

theorem value_rank {d : ℕ} (A : Mat d d) (w : ℕ) : (block A (0 : Mat w w)).rank ≤ d := by
  let X := padCols A w
  let Y := padRows (1 : Mat d d) w
  have eq : block A (0 : Mat w w) = X * Y := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [X, Y, block, padCols, padRows, Matrix.mul_apply, Matrix.one_apply]
  exact eq ▸ (Matrix.rank_mul_le_left X Y).trans X.rank_le_width

theorem frob_padRows {a b} (A : Mat a b) (w : ℕ) : frobenius (padRows A w) = frobenius A := by
  simp [Transformer.frobenius, padRows, Fin.sum_univ_add (a:=b) (b:=w)]

theorem frob_padCols {a b} (A : Mat a b) (w : ℕ) : frobenius (padCols A w) = frobenius A := by
  simp [Transformer.frobenius, padCols, Fin.sum_univ_add (a:=a) (b:=w)]

theorem marker_norm (w j : ℕ) : euclidean (marker w j) ≤ 1 := by
  apply NNReal.coe_le_coe.mp
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [euclidean_sq]
  simp only [NNReal.coe_one, one_pow, marker]
  have eq : (∑ i : Fin w, (if i.val = j then (1:ℝ) else 0)^2) =
      if h : j < w then 1 else 0 := by
    by_cases h : j < w
    · have test (i : Fin w) : i.val = j ↔ i = ⟨j,h⟩ := by simp [Fin.ext_iff]
      simp [test,h,ite_pow]
    · have test (i : Fin w) : i.val ≠ j := by have := i.isLt; omega
      simp [test,h]
  rw [eq]
  split <;> norm_num

theorem readout_norm {ι : Type} [Fintype ι] {d : ℕ} (U : Matrix ι (Fin d) ℝ) (w : ℕ) :
    spectral (fun i => Fin.append (U i) (0 : Vec w) : Matrix ι (Fin (d+w)) ℝ) ≤ spectral U := by
  apply NNReal.coe_le_coe.mp
  change ‖LinearMap.toContinuousLinearMap _‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let u : Vec d := fun i => x (i.castAdd w)
  let v : Vec w := fun i => x (i.natAdd d)
  have ex : Fin.append u v = (fun i => x i) := Fin.append_castAdd_natAdd
  have sq := append_sq u v
  have hu : (euclidean u : ℝ) ≤ euclidean (Fin.append u v) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp (by nlinarith [sq, sq_nonneg (euclidean v : ℝ)])
  let V : Matrix ι (Fin (d+w)) ℝ := fun i => Fin.append (U i) 0
  have eq : V.mulVec (fun i => x i) = U.mulVec u := by
    funext a
    change Communication.dot (Fin.append (U a) 0) _ = _
    rw [← ex, dot_append]
    simp [Communication.dot, Matrix.mulVec, dotProduct]
  change ‖(EuclideanSpace.equiv ι ℝ).symm (V.mulVec (fun i => x i))‖ ≤
      (spectral U : ℝ) * (euclidean (fun i => x i) : ℝ)
  rw [eq, ← ex]
  exact (U.l2_opNorm_mulVec ((EuclideanSpace.equiv _ ℝ).symm u)).trans
    (mul_le_mul_of_nonneg_left hu (spectral U).property)

end
end Huang.LagLift
