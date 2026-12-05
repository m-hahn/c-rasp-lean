import Huang.ParameterBounds
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Huang
open Communication
open scoped NNReal Matrix.L2OpNorm
noncomputable section

theorem OnGrid.mono {p q : ℕ} {x : ℝ} (h : OnGrid p x) (le : p ≤ q) : OnGrid q x := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨r * 2^k, by push_cast; rw [pow_add]; field_simp; ring⟩

namespace Transformer

/-- A nonempty ordered value path contains at least one rank-penalized matrix. -/
def usedPaths {d H : ℕ} : List (Layer d H) → Set (Mat d d)
  | [] => ∅
  | l :: ls => usedPaths ls ∪ {s | ∃ t ∈ valuePaths ls, ∃ h, s = t * (l.heads h).value}

theorem used_rank {d H r : ℕ} (ls : List (Layer d H))
    (bounds : ∀ l ∈ ls, ∀ h, (l.heads h).value.rank ≤ r) {s} (hs : s ∈ usedPaths ls) : s.rank ≤ r := by
  induction ls with
  | nil => exact False.elim hs
  | cons l ls ih =>
    rcases hs with hs | ⟨t, _, h, rfl⟩
    · exact ih (fun u hu => bounds u (List.mem_cons_of_mem _ hu)) hs
    · exact (Matrix.rank_mul_le_right ..).trans (bounds l List.mem_cons_self h)

theorem path_grid {d H p : ℕ} (ls : List (Layer d H))
    (params : ∀ l ∈ ls, ∀ h i j, OnGrid p ((l.heads h).value i j)) {s} (hs : s ∈ valuePaths ls) :
    ∀ i j, OnGrid (ls.length*p) (s i j) := by
  induction ls generalizing s with
  | nil =>
    obtain rfl : s = 1 := hs
    intro i j
    by_cases h : i = j
    · exact ⟨1, by simp [Matrix.one_apply, h]⟩
    · exact ⟨0, by simp [Matrix.one_apply, h]⟩
  | cons l ls ih =>
    simp only [List.length_cons, Nat.succ_mul]
    rcases hs with hs | ⟨t, ht, h, rfl⟩
    · exact fun i j => (ih (fun u hu => params u (List.mem_cons_of_mem _ hu)) hs i j).mono (by omega)
    · intro i j
      exact OnGrid.sum Finset.univ _ fun k _ => (ih (fun u hu => params u (List.mem_cons_of_mem _ hu)) ht i k).mul
        (params l List.mem_cons_self h k j)

private theorem matVec_grid {d p q : ℕ} {s : Mat d d} {u : Vec d}
    (hs : ∀ i j, OnGrid p (s i j)) (hu : ∀ i, OnGrid q (u i)) :
    ∀ i, OnGrid (p+q) (s.mulVec u i) := fun i =>
  OnGrid.sum Finset.univ _ (fun j _ => (hs i j).mul (hu j))

theorem alpha_grid {σ} {T : Transformer σ} {w p i j : ℕ} (grid : T.ParametersOnGrid w p)
    (hi : i < w) (hj : j < w) (h : T.HeadIndex) {s t} (hs : s ∈ valuePaths T.layers) (ht : t ∈ valuePaths T.layers) :
    OnGrid ((4+2*T.layers.length)*p) (T.alpha h s t (T.position i) (T.position j)) := by
  have values : ∀ l ∈ T.layers, ∀ a i j, OnGrid p ((l.heads a).value i j) := by
    intro l hl
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    exact fun a i j => (grid.2.2.2.1 (⟨k,hk⟩,a) i j).2.2
  have key := matVec_grid (fun i j => (grid.2.2.2.1 h i j).1)
    (matVec_grid (path_grid _ values hs) (grid.2.1 i hi))
  have query := matVec_grid (fun i j => (grid.2.2.2.1 h i j).2.1)
    (matVec_grid (path_grid _ values ht) (grid.2.1 j hj))
  convert OnGrid.sum Finset.univ _ (fun a _ => (key a).mul (query a)) using 1
  ring

private theorem mulVec_bound {d} (s : Mat d d) (x : Vec d) :
    euclidean (s.mulVec x) ≤ spectral s * euclidean x :=
  s.l2_opNNNorm_mulVec ((EuclideanSpace.equiv (Fin d) ℝ).symm x)

theorem path_bound {d H : ℕ} (ls : List (Layer d H)) {K : ℝ≥0} (one : 1 ≤ K)
    (bounds : ∀ l ∈ ls, ∀ h, spectral (l.heads h).value ≤ K) {s} (hs : s ∈ valuePaths ls) (x : Vec d) :
    euclidean (s.mulVec x) ≤ K^ls.length * euclidean x := by
  induction ls generalizing s x with
  | nil => obtain rfl : s = 1 := hs; simp
  | cons l ls ih =>
    have tail := fun u hu => bounds u (List.mem_cons_of_mem l hu)
    rcases hs with hs | ⟨t, ht, a, rfl⟩
    · exact (ih tail hs x).trans (mul_le_mul_right' (pow_le_pow_right' one (by simp)) _)
    · rw [← Matrix.mulVec_mulVec, List.length_cons, pow_succ, mul_assoc]
      exact (ih tail ht _).trans (mul_le_mul_left' ((mulVec_bound _ _).trans
        (mul_le_mul_right' (bounds l List.mem_cons_self a) _)) _)

private theorem dot_bound {d} (x y : Vec d) : |dot x y| ≤ (euclidean x : ℝ) * (euclidean y : ℝ) := by
  have h := abs_real_inner_le_norm ((WithLp.equiv 2 _).symm y) ((WithLp.equiv 2 _).symm x)
  simpa [EuclideanSpace.inner_piLp_equiv_symm, dot, dotProduct, euclidean, mul_comm] using h

/-- The norm bound uses the penalized product KᵀQ directly. The individual
spectral norms of K and Q can be arbitrarily large under the regularizer. -/
theorem alpha_bound {σ} {T : Transformer σ} {K : ℝ≥0} (one : 1 ≤ K)
    (values : ∀ l ∈ T.layers, ∀ h, spectral (l.heads h).value ≤ K)
    (h : T.HeadIndex) (hq : spectral ((T.atHead h).key.transpose * (T.atHead h).query) ≤ K)
    {s t} (hs : s ∈ valuePaths T.layers) (ht : t ∈ valuePaths T.layers)
    {u v} (hu : euclidean u ≤ K) (hv : euclidean v ≤ K) :
    |T.alpha h s t u v| ≤ ((K^(2*T.layers.length+3) : ℝ≥0) : ℝ) := by
  let a := (T.atHead h).key
  let b := (T.atHead h).query
  let x := s.mulVec u
  let y := t.mulVec v
  have move : dot (a.mulVec x) (b.mulVec y) = dot x ((a.transpose*b).mulVec y) := by
    change a.mulVec x ⬝ᵥ b.mulVec y = x ⬝ᵥ (a.transpose*b).mulVec y
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x a.transpose, Matrix.vecMul_transpose]
  change |dot (a.mulVec x) (b.mulVec y)| ≤ _
  rw [move]
  apply (dot_bound _ _).trans
  change ((euclidean x * euclidean ((a.transpose * b).mulVec y) : ℝ≥0) : ℝ) ≤ _
  apply NNReal.coe_le_coe.mpr
  have boundX := (path_bound _ one values hs u).trans (mul_le_mul_left' hu _)
  have boundY := (path_bound _ one values ht v).trans (mul_le_mul_left' hv _)
  calc
    _ ≤ (K^T.layers.length*K) * (K * (K^T.layers.length*K)) := mul_le_mul' boundX
      ((mulVec_bound _ _).trans (mul_le_mul' hq boundY))
    _ = _ := by rw [pow_add, pow_mul']; ring

end Transformer
end
end Huang
