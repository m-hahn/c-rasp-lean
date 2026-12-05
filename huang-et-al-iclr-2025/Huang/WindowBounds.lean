import Huang.ScalarBounds
import Huang.Encoding

namespace Huang.PeriodicLift
open Transformer Sparse LagLift Communication
open scoped NNReal
noncomputable section

variable {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ] {policy M} {w : ℕ}

structure Budget (t : FiniteTransformer σ policy M w) (K : ℕ) : Prop where
  param : t.paramBits ≤ K
  att : t.attBits ≤ K
  depth : t.model.layers.length ≤ K
  heads : t.model.heads ≤ K
  embed : ∀ a, euclidean (t.model.embed a) ≤ K
  position : ∀ j < w, euclidean (t.model.position j) ≤ K
  readout : spectral t.model.readout ≤ K
  score : ∀ h, spectral ((t.model.atHead h).key.transpose * (t.model.atHead h).query) ≤ K
  value : ∀ h, spectral (t.model.atHead h).value ≤ K
  A : ∀ l : t.model.LayerIndex, Transformer.frobenius (t.model.layers.get l).A ≤ K
  B : ∀ l : t.model.LayerIndex, Transformer.frobenius (t.model.layers.get l).B ≤ K
  bias : ∀ l : t.model.LayerIndex, euclidean (t.model.layers.get l).bias ≤ K

theorem budget (t : FiniteTransformer σ policy M w) (K : ℕ)
    (bound : t.model.regularizer w t.paramBits t.attBits ≤ K) : Budget t K := by
  let T := t.model
  have old {x : ℝ≥0} (hm : x ∈ T.fixedCharges t.attBits) : x ≤ K :=
    (List.le_sum_of_mem hm).trans (fixed_le T bound)
  have sup {ι : Type} [Fintype ι] (f : ι → ℝ≥0) (hm : Finset.univ.sup f ∈ T.fixedCharges t.attBits) (i) :
      f i ≤ K := (Finset.le_sup (Finset.mem_univ i)).trans (old hm)
  refine ⟨?_,?_,?_,?_,sup (fun a => euclidean (T.embed a)) (by simp [fixedCharges]),?_,old (x:=spectral T.readout) (by simp [fixedCharges]),
    sup (fun h => spectral ((T.atHead h).key.transpose * (T.atHead h).query)) (by simp [fixedCharges]),
    sup (fun h => spectral (T.atHead h).value) (by simp [fixedCharges]),
    sup (fun l : T.LayerIndex => Transformer.frobenius (T.layers.get l).A) (by simp [fixedCharges]),
    sup (fun l : T.LayerIndex => Transformer.frobenius (T.layers.get l).B) (by simp [fixedCharges]),
    sup (fun l : T.LayerIndex => euclidean (T.layers.get l).bias) (by simp [fixedCharges])⟩
  · exact_mod_cast (T.precision_le_cost ..).trans bound
  · exact_mod_cast old (x:=(t.attBits : ℝ≥0)) (by simp [fixedCharges])
  · exact_mod_cast old (x:=(T.layers.length : ℝ≥0)) (by simp [fixedCharges])
  · exact_mod_cast old (x:=(T.heads : ℝ≥0)) (by simp [fixedCharges])
  · intro j hj
    apply (Finset.le_sup (f:=fun i => euclidean (T.position i)) (Finset.mem_range.mpr hj)).trans
    change (T.posCost w : ℝ) ≤ K
    have pe : 0 ≤ ∑ j ∈ Finset.range w, T.energy j := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg (α:=ℝ) t.paramBits) (T.fixedCost t.attBits).property)).trans
      ((le_add_of_nonneg_right pe).trans bound)

private theorem pair_abs (t : FiniteTransformer σ policy M w) {K} (b : Budget t K)
    (h : t.model.HeadIndex) {i j : ℕ} (hi : i < w) (hj : j < w) :
    |pair (t.model.atHead h) t.model.position i j| ≤ ((K+1 : ℕ) : ℝ)^(2*K+3) := by
  let T := t.model
  let N := ((K+1 : ℕ) : ℝ≥0)
  have le : (K : ℝ≥0) ≤ N := by dsimp [N]; exact_mod_cast Nat.le_succ K
  have vs (L : Layer T.width T.heads) (hl : L ∈ T.layers) (a : Fin T.heads) : spectral (L.heads a).value ≤ N := by
    obtain ⟨l,lt,rfl⟩ := List.getElem_of_mem hl
    exact (b.value (⟨l,lt⟩,a)).trans le
  have one : (1 : ℝ≥0) ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_pos K
  have pre := alpha_bound one vs h ((b.score h).trans le) (one_path T.layers) (one_path T.layers)
      ((b.position i hi).trans le) ((b.position j hj).trans le)
  simp only [alpha,Matrix.one_mulVec] at pre
  apply pre.trans
  change ((N^(2*T.layers.length+3) : ℝ≥0) : ℝ) ≤ ((N^(2*K+3) : ℝ≥0) : ℝ)
  exact NNReal.coe_le_coe.mpr (pow_le_pow_right' one (by have := b.depth; dsimp [T]; omega))

def alphabetBound (K : ℕ) := (K+1)^(2*K+3) * 2^(4*K)

private theorem scalar_mem {K b p : ℕ} {x : ℝ} (hb : alphabetBound K ≤ b) (hp : p ≤ 4*K)
    (g : OnGrid p x) (h : |x| ≤ ((K+1:ℕ):ℝ)^(2*K+3)) : x ∈ scalarAlphabet p b := by
  apply mem_scalarAlphabet g
  apply (mul_le_mul h (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp) (by positivity) (by positivity)).trans
  exact_mod_cast hb

theorem full_alphabet (t : FiniteTransformer σ policy M w) {K b D R : ℕ} (B : Budget t K)
    (db : D ≤ w) (rb : R ≤ w) (pos : 0 < D) (hb : alphabetBound K ≤ b) :
    let T := t.model
    let N := model T D R
    let mem := fun x => x ∈ scalarAlphabet (4*t.paramBits) b
    (∀ a i, mem (N.embed a i)) ∧ (∀ j i, mem (N.position j i)) ∧ (∀ a i, mem (N.readout a i)) ∧
    (∀ h : N.HeadIndex, (∀ i j, mem (((N.atHead h).key.transpose * (N.atHead h).query) i j)) ∧
      (∀ i j, mem ((N.atHead h).value i j)) ∧ (∀ j, mem ((N.atHead h).spec.position j))) ∧
    (∀ l : N.LayerIndex, (∀ i j, mem ((N.layers.get l).A i j)) ∧ (∀ i j, mem ((N.layers.get l).B i j)) ∧
      (∀ i, mem ((N.layers.get l).bias i))) ∧ mem 0 ∧ mem 1 := by
  classical
  let T := t.model
  let p := t.paramBits
  let mem := fun x => x ∈ scalarAlphabet (4*p) b
  let maxVal : ℝ := ((K+1 : ℕ) : ℝ)^(2*K+3)
  have hp : 4*p ≤ 4*K := Nat.mul_le_mul_left _ B.param
  have big : (K:ℝ)+1 ≤ maxVal := by
    change _ ≤ ((K+1 : ℕ):ℝ)^_
    push_cast
    simpa using pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) K] : 1 ≤ (K:ℝ)+1) (show 1 ≤ 2*K+3 by omega)
  have small {x : ℝ} (hx : OnGrid p x) (bound : |x| ≤ K) : mem x :=
    scalar_mem hb hp (hx.mono (by omega)) (bound.trans ((by linarith : (K:ℝ) ≤ (K:ℝ)+1).trans big))
  have zero : mem 0 := small (OnGrid.zero _) (by simp)
  have one : mem 1 := scalar_mem hb hp ((show OnGrid 0 1 from ⟨1,by norm_num⟩).mono (by omega))
    (by rw [abs_one]; exact (by linarith [Nat.cast_nonneg (α:=ℝ) K] : 1 ≤ (K:ℝ)+1).trans big)
  have app {a d : ℕ} (u : Vec a) (v : Vec d) (hu : ∀ i, mem (u i)) (hv : ∀ j, mem (v j)) : ∀ i, mem (Fin.append u v i) := by
    intro i
    induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;> first | apply hu | apply hv
  have blk {a b d e : ℕ} (A : Mat a b) (C : Mat d e) (hA : ∀ i j, mem (A i j)) (hC : ∀ i j, mem (C i j)) :
      ∀ i j, mem (block A C i j) := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [block,Fin.append_left] using app (A i) (0 : Vec e) (hA i) (fun _ => zero)
    | right i => simpa only [block,Fin.append_right] using app (0 : Vec b) (C i) (fun _ => zero) (hC i)
  have position (i : ℕ) (hi : i < w) (j) : mem (T.position i j) :=
    small (t.grid.2.1 i hi j) ((entry_vec _ _).trans (show (euclidean _ : ℝ) ≤ K from B.position i hi))
  refine ⟨fun a => app _ _ (fun i => small (t.grid.1 a i) ((entry_vec _ _).trans (show (euclidean _ : ℝ) ≤ K from B.embed a))) (fun _ => zero),
    fun j => app _ _ (position _ ((Nat.mod_lt _ pos).trans_le db)) (fun i => ?_),
    fun a => app _ _ (fun i => small (t.grid.2.2.1 a i) ((entry_matrix _ a i).trans (show (spectral _ : ℝ) ≤ K from B.readout))) (fun _ => zero),
    ?_,?_,zero,one⟩
  · unfold marker; split <;> assumption
  · intro h
    let a := oldHead T D R h
    rw [head_get]
    change (∀ i j, mem (((block (T.atHead a).key (1 : Mat D D)).transpose * block (T.atHead a).query (cancel (T.atHead a) T.position D)) i j)) ∧ _ ∧ _
    rw [block_transpose,block_product,Matrix.transpose_one,Matrix.one_mul]
    refine ⟨blk _ _ (fun i j => ?_) (fun i j => ?_),blk _ _ (fun i j => small ((t.grid.2.2.2.1 a i j).2.2)
      ((entry_matrix _ i j).trans (show (spectral _ : ℝ) ≤ K from B.value a))) (fun _ _ => zero),fun j => ?_⟩
    · have grid : OnGrid (p+p) (((T.atHead a).key.transpose * (T.atHead a).query) i j) :=
        OnGrid.sum Finset.univ _ (fun u _ => ((t.grid.2.2.2.1 a u i).1).mul (t.grid.2.2.2.1 a u j).2.1)
      apply scalar_mem hb hp (grid.mono (by omega))
      exact (entry_matrix _ i j).trans ((show (spectral _ : ℝ) ≤ K from B.score a).trans ((by linarith : (K:ℝ) ≤ (K:ℝ)+1).trans big))
    · apply scalar_mem hb hp (neg_grid (pair_grid T t.grid (i.isLt.trans_le db) (j.isLt.trans_le db) a))
      rw [abs_neg]
      exact pair_abs t B a (i.isLt.trans_le db) (j.isLt.trans_le db)
    · change mem (if j < R then pair _ _ 0 j else 0)
      split
      · rename_i hj
        exact scalar_mem hb hp (pair_grid T t.grid (by omega) (by omega) a) (pair_abs t B a (by omega) (by omega))
      · exact zero
  · intro l
    rw [layer_get]
    let m := oldLayer T D R l
    have g := t.grid.2.2.2.2 m
    refine ⟨fun i => app _ _ (fun j => small (g.1 i j) ((entry_frob _ _ _).trans (show (Transformer.frobenius _ : ℝ) ≤ K from B.A m))) (fun _ => zero),
      ?_,fun i => small (g.2.2 i) ((entry_vec _ i).trans (show (euclidean _ : ℝ) ≤ K from B.bias m))⟩
    intro i
    induction i using Fin.addCases with
    | left i =>
      simp only [layer,LagLift.layer,padCols,Fin.append_left]
      exact fun j => small (g.2.1 i j) ((entry_frob _ _ _).trans (show (Transformer.frobenius _ : ℝ) ≤ K from B.B m))
    | right i => simp only [layer,LagLift.layer,padCols,Fin.append_right]; exact fun _ => zero

end
end Huang.PeriodicLift
