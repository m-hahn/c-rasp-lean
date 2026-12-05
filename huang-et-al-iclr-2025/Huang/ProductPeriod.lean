import Huang.Periodicity
import Huang.ValuePaths

namespace Huang.Transformer
open Communication
noncomputable section

variable {σ : Type}

/-- Matrix of one positional product over the finite window. -/
def positionProduct (T : Transformer σ) (w : ℕ) (h : T.HeadIndex) (S U : Mat T.width T.width) :
    Mat w w := fun i j => T.alpha h S U (T.position i) (T.position j)

private def positions (T : Transformer σ) (w : ℕ) : Mat T.width w := fun i j => T.position j i

private theorem product_factorization (T : Transformer σ) (w) (h : T.HeadIndex) (S U) :
    T.positionProduct w h S U =
    ((T.atHead h).key * (S * T.positions w)).transpose * ((T.atHead h).query * (U * T.positions w)) := by
  ext i j
  simp [positionProduct, alpha, dot, Matrix.mul_apply, Matrix.mulVec, dotProduct, positions,
    Matrix.transpose_apply, mul_comm]

theorem product_rank (T : Transformer σ) (w) (h : T.HeadIndex) (S U) :
    (T.positionProduct w h S U).rank ≤ min S.rank U.rank := by
  rw [product_factorization]
  apply le_min
  · apply (Matrix.rank_mul_le_left _ _).trans
    rw [Matrix.rank_transpose]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
  · exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _))

/-- The signed diagonal of a translation-invariant product, with zero-based
indices. Both argument orders are used by causal multilayer attention. -/
private def diagonal (f : ℕ → ℕ → ℝ) (z : ℤ) := f (-z).toNat z.toNat

private theorem on_diagonal {f : ℕ → ℕ → ℝ} {w : ℕ}
    (inv : ∀ i j o, i+o < w → j+o < w → f i j = f (i+o) (j+o))
    {i j : ℕ} (hi : i < w) (hj : j < w) : f i j = diagonal f ((j:ℤ)-i) := by
  unfold diagonal
  by_cases le : i ≤ j
  · have eq := inv 0 (j-i) i (by omega) (by omega)
    rw [show (-(↑j-(i:ℤ))).toNat = 0 by omega, show ((j:ℤ)-i).toNat = j-i by omega]
    simpa [Nat.sub_add_cancel le] using eq.symm
  · have eq := inv (i-j) 0 j (by omega) (by omega)
    rw [show (-(↑j-(i:ℤ))).toNat = i-j by omega, show ((j:ℤ)-i).toNat = 0 by omega]
    simpa [Nat.sub_add_cancel (by omega : j ≤ i)] using eq.symm

/-- Lemma 48 on the windows needed for Theorem 7. A rank bound on either
value path and a finite scalar alphabet suffice. Every offset is included. -/
theorem periodic_product (T : Transformer σ) {n : ℕ} (invariant : T.Invariant (3*n))
    (h : T.HeadIndex) {S U : Mat T.width T.width} (hs : S ∈ valuePaths T.layers) (hu : U ∈ valuePaths T.layers)
    (alphabet : Finset ℝ)
    (entries : ∀ i j, T.positionProduct (3*n) h S U i j ∈ alphabet)
    (large : (alphabet.card ^ min S.rank U.rank)^2 < n) :
    ∃ p : ℕ, 0 < p ∧ p ≤ (alphabet.card ^ min S.rank U.rank)^2 ∧
      ∀ i < 2*n, ∀ j < 2*n, ∀ o, i+o < 3*n → j+o < 3*n →
        T.alpha h S U (T.position (i+o)) (T.position (j+o)) =
        T.alpha h S U (T.position (i%p)) (T.position (j%p)) := by
  let f := fun i j => T.alpha h S U (T.position i) (T.position j)
  let a := T.positionProduct (3*n) h S U
  have inv := (invariant.1 h S hs U hu).1
  have card : 0 < alphabet.card := by
    have hn : 0 < n := by omega
    exact Finset.card_pos.mpr ⟨_, entries ⟨0, by omega⟩ ⟨0, by omega⟩⟩
  have bound : (alphabet.card ^ a.rank)^2 ≤ (alphabet.card ^ min S.rank U.rank)^2 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right card (T.product_rank _ h S U)) _
  obtain ⟨p, hp, hb, period⟩ := rank_test_window_period n (diagonal f) alphabet a
    (fun i j => on_diagonal inv i.isLt j.isLt) entries (bound.trans_lt large)
  refine ⟨p, hp, hb.trans bound, fun i hi j hj o ho₁ ho₂ => ?_⟩
  exact (inv i j o ho₁ ho₂).symm.trans ((on_diagonal inv (by omega : i < 3*n) (by omega : j < 3*n)).trans
    ((period i hi j hj).trans (on_diagonal inv ((Nat.mod_le ..).trans_lt (by omega : i < 3*n))
      ((Nat.mod_le ..).trans_lt (by omega : j < 3*n))).symm))

def ProductsPeriodicThrough (T : Transformer σ) (D test window : ℕ) :=
  ∀ (h : T.HeadIndex) (S U : Mat T.width T.width),
    S ∈ valuePaths T.layers → U ∈ valuePaths T.layers →
    (S ∈ usedPaths T.layers ∨ U ∈ usedPaths T.layers) →
    ∀ i < test, ∀ j < test, ∀ o, i+o < window → j+o < window →
      T.alpha h S U (T.position (i+o)) (T.position (j+o)) =
      T.alpha h S U (T.position (i%D)) (T.position (j%D))

/-- For *all* models below a regularizer bound, one common period works for
every positional product involving a nonempty value path, at every test
position and offset. The period is deliberately a coarse bound. -/
theorem uniform_product_period [Fintype σ] [LinearOrder σ] [Nonempty σ] (K : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ {policy M} (n : Stage) (t : FiniteTransformer σ policy M (3*n.val)),
      t.model.regularizer (3*n.val) t.paramBits t.attBits ≤ K →
      t.model.ProductsPeriodicThrough D (2*n.val) (3*n.val) := by
  classical
  let q := (4+2*K)*K
  let A := (K+1)^(2*K+3)
  let alphabet := scalarAlphabet q (A * 2^q)
  let B := (alphabet.card^K)^2
  let D := (2*B+1).factorial
  refine ⟨D, Nat.factorial_pos _, fun {policy M} n t cost h S U hs hu used i hi j hj o hoi hoj => ?_⟩
  let T := t.model
  have inv := (t.invariant.1 h S hs U hu).1
  by_cases small : n.val ≤ B
  · have hb : 2*B+1 ≤ D := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial (by omega) le_rfl)
    rw [Nat.mod_eq_of_lt (by omega : i < D), Nat.mod_eq_of_lt (by omega : j < D)]
    exact (inv i j o hoi hoj).symm
  have extra : 0 ≤ ∑ j ∈ Finset.range (3*n.val), T.energy j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (t.paramBits : ℝ) + (T.fixedCost t.attBits : ℝ) + (T.posCost (3*n.val) : ℝ) +
    ∑ j ∈ Finset.range (3*n.val), T.energy j ≤ K at cost
  have fixed : T.fixedCost t.attBits ≤ (K : NNReal) := by
    change (T.fixedCost t.attBits : ℝ) ≤ (K : ℝ)
    exact (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) t.paramBits)).trans
      ((le_add_of_nonneg_right (T.posCost (3*n.val)).property).trans ((le_add_of_nonneg_right extra).trans cost))
  have charge {x : NNReal} (hx : x ∈ T.fixedCharges t.attBits) : x ≤ K := (List.le_sum_of_mem hx).trans fixed
  have headBound (f : T.HeadIndex → NNReal) (hm : Finset.univ.sup f ∈ T.fixedCharges t.attBits) (a) : f a ≤ K :=
    (Finset.le_sup (Finset.mem_univ _)).trans (charge hm)
  have L : T.layers.length ≤ K := by
    exact_mod_cast charge (x:=(T.layers.length : NNReal)) (by simp [fixedCharges])
  have prec : t.paramBits ≤ K := by exact_mod_cast (T.precision_le_cost _ _ _).trans cost
  have values : ∀ l ∈ T.layers, ∀ a, spectral (l.heads a).value ≤ (K : NNReal) := by
    intro l hl a
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hl
    exact headBound (fun z => spectral (T.atHead z).value) (by simp [fixedCharges]) (⟨j,hj⟩,a)
  have ranks : ∀ l ∈ T.layers, ∀ a, (l.heads a).value.rank ≤ K := by
    intro l hl a
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hl
    exact_mod_cast headBound (fun z => ((T.atHead z).value.rank : NNReal)) (by simp [fixedCharges]) (⟨j,hj⟩,a)
  have score := headBound (fun z => spectral ((T.atHead z).key.transpose * (T.atHead z).query)) (by simp [fixedCharges]) h
  have pos (j) (hj : j < 3*n.val) : euclidean (T.position j) ≤ (K : NNReal) := by
    apply (Finset.le_sup (Finset.mem_range.mpr hj)).trans
    change (T.posCost (3*n.val) : ℝ) ≤ (K : ℝ)
    exact (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg (α:=ℝ) t.paramBits)
      (T.fixedCost t.attBits).property)).trans ((le_add_of_nonneg_right extra).trans cost)
  have rankBound : min S.rank U.rank ≤ K := by
    rcases used with used | used
    · exact (min_le_left ..).trans (used_rank _ ranks used)
    · exact (min_le_right ..).trans (used_rank _ ranks used)
  have nonempty : 0 < alphabet.card := Finset.card_pos.mpr ⟨0, mem_scalarAlphabet (OnGrid.zero q) (by simp)⟩
  have bound : (alphabet.card ^ min S.rank U.rank)^2 ≤ B :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right nonempty rankBound) _
  have one : (1:NNReal) ≤ K+1 := by simp
  have up : (K:NNReal) ≤ K+1 := by simp
  have entries (i j : Fin (3*n.val)) : T.positionProduct _ h S U i j ∈ alphabet := by
    apply mem_scalarAlphabet
    · change t.model.layers.length ≤ K at L
      exact (alpha_grid t.grid i.isLt j.isLt h hs hu).mono (Nat.mul_le_mul (by omega) prec)
    · have hnorm := alpha_bound one (fun l hl a => (values l hl a).trans up) h (score.trans up)
        hs hu ((pos i i.isLt).trans up) ((pos j j.isLt).trans up)
      have cap : ((K+1 : NNReal)^(2*T.layers.length+3)) ≤ A := by
        exact_mod_cast Nat.pow_le_pow_right (Nat.succ_pos K) (by omega : 2*T.layers.length+3 ≤ 2*K+3)
      change |T.alpha h S U (T.position i) (T.position j)| * 2^q ≤ _
      push_cast
      exact mul_le_mul_of_nonneg_right (hnorm.trans (show (_ : ℝ) ≤ (A : ℝ) from cap)) (by positivity)
  obtain ⟨p,hp,pBound,matchPos⟩ := T.periodic_product t.invariant h hs hu alphabet entries (by omega)
  have divides : p ∣ D := Nat.dvd_factorial hp (by omega)
  have matchMod := matchPos (i%D) ((Nat.mod_le ..).trans_lt hi) (j%D) ((Nat.mod_le ..).trans_lt hj) 0
    (by have := Nat.mod_le i D; omega) (by have := Nat.mod_le j D; omega)
  simp only [Nat.add_zero, Nat.mod_mod_of_dvd _ divides] at matchMod
  exact (matchPos i hi j hj o hoi hoj).trans matchMod.symm

end
end Huang.Transformer
