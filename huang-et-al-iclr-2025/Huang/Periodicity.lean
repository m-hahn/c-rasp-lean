import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic

/-! A rank argument for the specific 3n-to-2n windows of Theorem 7. A row is
determined by its entries on a basis of columns. Sampling a pair of rows, one
near each end, yields a single period for positive and negative test lags. -/

namespace Huang
noncomputable section

/-- A rank-r matrix over a finite set of scalar values has at most |S|^r
distinct rows, independently of its dimensions. -/
theorem row_signatures {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℝ) (s : Finset ℝ)
    (entries : ∀ i j, a i j ∈ s) :
    ∃ code : Fin m → (Fin a.rank → s), ∀ i j, code i = code j → ∀ k, a i k = a j k := by
  classical
  rw [a.rank_eq_finrank_span_cols]
  obtain ⟨cols, hc, span_eq, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range a.col)
  choose col hcol using hc
  refine ⟨fun i t => ⟨a i (col t), entries _ _⟩, ?_⟩
  intro i j eq k
  have forBasis (t) : cols t i = cols t j := by
    rw [← hcol t]
    exact congrArg Subtype.val (congrFun eq t)
  have extend (v : Fin m → ℝ) (hv : v ∈ Submodule.span ℝ (Set.range cols)) : v i = v j := by
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨t, rfl⟩ := hv; exact forBasis t
    | zero => rfl
    | add x y _ _ hx hy => exact congrArg₂ (·+·) hx hy
    | smul c x _ hx => exact congrArg (c * ·) hx
  exact extend (a.col k) (by rw [span_eq]; exact Submodule.subset_span (Set.mem_range_self k))

private theorem reduce_mod {β : Type} (f : ℕ → β) {p n : ℕ} (hp : 0 < p)
    (step : ∀ i, p ≤ i → i < n → f i = f (i-p)) : ∀ i < n, f i = f (i%p) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases small : i < p
    · rw [Nat.mod_eq_of_lt small]
    · have hpi : p ≤ i := by omega
      exact (step i hpi hi).trans ((ih (i-p) (by omega) (by omega)).trans
        (congrArg f (Nat.mod_eq_sub_mod hpi).symm))

/-- A translation-invariant square described by at most B row types has a
uniform period at most B² on the full 2n test square once n > B². -/
theorem test_window_period {α G : Type} [Fintype G] {n : ℕ} (lag : ℤ → α)
    (tag : Fin (3*n) → G) (same : ∀ i j, tag i = tag j → ∀ k : Fin (3*n),
      lag (k.val - (i.val : ℤ)) = lag (k.val - (j.val : ℤ)))
    (large : Fintype.card G ^ 2 < n) :
    ∃ p : ℕ, 0 < p ∧ p ≤ Fintype.card G ^ 2 ∧ ∀ i < 2*n, ∀ j < 2*n,
      lag ((j:ℤ)-i) = lag (((j%p : ℕ):ℤ) - ((i%p : ℕ):ℤ)) := by
  classical
  let B := Fintype.card G ^ 2
  let first (t : Fin (B+1)) : Fin (3*n) := ⟨t.val, by have := t.isLt; change B < n at large; omega⟩
  let last (t : Fin (B+1)) : Fin (3*n) := ⟨2*n + t.val, by have := t.isLt; change B < n at large; omega⟩
  let pair (t : Fin (B+1)) := (tag (first t), tag (last t))
  obtain ⟨s,t,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt pair (by simp [B, pow_two])
  have ordered : ∃ s t : Fin (B+1), s < t ∧ pair s = pair t := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨s,t,h,eq⟩
    · exact ⟨t,s,h,eq.symm⟩
  obtain ⟨u,v,lt,uv⟩ := ordered
  have hu := u.isLt
  have hv := v.isLt
  change u.val < v.val at lt
  change B < n at large
  let p := v.val - u.val
  have hp : 0 < p := by dsimp [p]; omega
  have diff : (p : ℤ) = (v.val : ℤ) - u.val := Int.ofNat_sub (by omega)
  have period (z : ℤ) (lo : -(2*(n:ℤ)) ≤ z) (hi : z < 2*(n:ℤ)) : lag z = lag (z-p) := by
    by_cases nonneg : 0 ≤ z+u.val
    · let k : Fin (3*n) := ⟨(z+u.val).toNat, by omega⟩
      have eq := same _ _ (congrArg Prod.fst uv) k
      change lag ((k.val:ℤ)-u.val) = lag ((k.val:ℤ)-v.val) at eq
      have hk : (k.val:ℤ) = z+u.val := Int.toNat_of_nonneg nonneg
      convert eq using 2 <;> omega
    · let k : Fin (3*n) := ⟨(z + (2*(n:ℤ)+u.val)).toNat, by omega⟩
      have eq := same _ _ (congrArg Prod.snd uv) k
      change lag ((k.val:ℤ)-((2*n+u.val : ℕ):ℤ)) = lag ((k.val:ℤ)-((2*n+v.val : ℕ):ℤ)) at eq
      have hk : (k.val:ℤ) = z + (2*(n:ℤ)+u.val) := Int.toNat_of_nonneg (by omega)
      push_cast at eq
      convert eq using 2 <;> omega
  refine ⟨p, hp, by change v.val-u.val ≤ B; omega, fun i hi j hj => ?_⟩
  have rows := reduce_mod (fun k : ℕ => lag ((j:ℤ)-k)) hp (n:=2*n) (fun k hpk hk => by
    have e := period ((j:ℤ)-(k-p : ℕ)) (by omega) (by omega)
    convert e.symm using 2; omega) i hi
  refine rows.trans (reduce_mod (fun k : ℕ => lag ((k:ℤ)-(i%p : ℕ))) hp (n:=2*n) ?_ j hj)
  intro k hpk hk
  have hi' := Nat.mod_le i p
  convert period ((k:ℤ)-(i%p : ℕ)) (by omega) (by omega) using 2
  omega

/-- Specialization to the finite-precision product matrices. The period bound
depends on the rank and the cardinality of the scalar range. -/
theorem rank_test_window_period (n : ℕ) (g : ℤ → ℝ) (s : Finset ℝ)
    (a : Matrix (Fin (3*n)) (Fin (3*n)) ℝ)
    (toeplitz : ∀ i j, a i j = g ((j.val : ℤ)-i.val))
    (entries : ∀ i j, a i j ∈ s) (large : (s.card ^ a.rank)^2 < n) :
    ∃ p : ℕ, 0 < p ∧ p ≤ (s.card^a.rank)^2 ∧ ∀ i < 2*n, ∀ j < 2*n,
      g ((j:ℤ)-i) = g (((j%p : ℕ):ℤ) - ((i%p : ℕ):ℤ)) := by
  classical
  obtain ⟨tag, same⟩ := row_signatures a s entries
  simpa using test_window_period g tag (fun i j eq k => (toeplitz i k).symm.trans
    ((same i j eq k).trans (toeplitz j k))) (by simpa using large)


end
end Huang
