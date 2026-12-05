import Huang.Precision
import Huang.Execution

namespace Huang.Routing
open Communication
open scoped NNReal
noncomputable section

def magnitude (p : ℕ) : ℝ := p+2

theorem integer_grid (p : ℕ) (z : ℤ) : OnGrid p (z : ℝ) :=
  (show OnGrid 0 (z:ℝ) from ⟨z,by simp⟩).mono (by omega)

theorem integer_margin (p : ℕ) (M : Margins) (z : ℤ) : HeadSpec.AwayFromBoundaries p M.η (z:ℝ) := by
  intro t
  let k := z*(2:ℤ)^p - t
  have eq : (k : ℝ) = (z:ℝ)*2^p - t := by simp [k]
  apply M.η_le.trans
  rw [show (z:ℝ)*2^p-((t:ℝ)+1/2) = (k:ℝ)-1/2 by linarith]
  by_cases h : k ≤ 0
  · have hh : (k:ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith : (k:ℝ)-1/2 ≤ 0)]; linarith
  · have hh : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rw [abs_of_nonneg (by linarith : 0 ≤ (k:ℝ)-1/2)]; linarith

theorem zero_weight (p n : ℕ) : expWeight p n 0 = (2^p : ℕ) := by
  rw [expWeight, (OnGrid.zero p).gridValue_eq, Real.rpow_zero, one_mul]
  congr 1
  apply (Nat.floor_eq_iff (by positivity)).mpr
  push_cast
  constructor <;> linarith

theorem off_weight (p : ℕ) {n : ℕ} (hn : 2 ≤ n) : expWeight p n (-magnitude p) = 0 := by
  have g : OnGrid p (-magnitude p) := by simpa [magnitude] using integer_grid p (-((p:ℤ)+2))
  rw [expWeight,g.gridValue_eq, Nat.cast_eq_zero]
  apply Nat.eq_zero_of_le_zero
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt_one (by positivity)).mpr
  have nn : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.rpow_neg (by positivity),show magnitude p = ((p+2:ℕ):ℝ) by simp [magnitude],Real.rpow_natCast]
  have le := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) nn (p+2)
  have pos : 0 < (n:ℝ)^(p+2) := by positivity
  rw [← div_eq_inv_mul]
  have half : (2:ℝ)^p / (n:ℝ)^(p+2) ≤ 1/4 := by
    apply (div_le_iff₀ pos).mpr
    rw [pow_add] at le
    nlinarith
  linarith

theorem one_weight (p : ℕ) (s : ℝ) : expWeight p 1 s = (2^p : ℕ) := by
  rw [← zero_weight p 1]
  simp [expWeight]

theorem average_zero {P : Type} [Fintype P] (v : P → ℝ) : average (fun _ => 0) v = 0 := by simp [average]

theorem average_one {P : Type} [Fintype P] (wt : P → ℝ≥0) (i : P) (pos : wt i ≠ 0) :
    average wt (fun _ => 1) = 1 := by
  have le := Finset.single_le_sum (f:=fun i => (wt i : ℝ)) (fun i _ => (wt i).property) (Finset.mem_univ i)
  have nz : 0 < ∑ i, (wt i : ℝ) := (show 0 < (wt i : ℝ) from NNReal.coe_pos.mpr (pos_of_ne_zero pos)).trans_le le
  simp [average,div_self nz.ne']

theorem average_single {P : Type} [Fintype P] [DecidableEq P] (j : P) (w : ℝ≥0) (nz : w ≠ 0) (v : P → ℝ) :
    average (fun i => if i = j then w else 0) v = v j := by
  have nonzero : (w:ℝ) ≠ 0 := by exact_mod_cast nz
  simp [average,ite_mul,apply_ite ((↑) : ℝ≥0 → ℝ), nonzero]

end
end Huang.Routing
