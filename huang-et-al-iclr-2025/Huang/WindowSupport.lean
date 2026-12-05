import Huang.WindowReplay
import Huang.Restriction

namespace Huang.PeriodicLift
open Transformer Sparse LagLift
open scoped NNReal
noncomputable section

variable {σ : Type} [Fintype σ] (T : Transformer σ) (D : ℕ)

def coordinates : Finset (Fin T.width) :=
  Finset.univ.biUnion (fun a => support (T.embed a)) ∪
  Finset.univ.biUnion (fun j : Fin D => support (T.position j.val)) ∪
  Finset.univ.biUnion (fun h : T.HeadIndex => rows (T.atHead h).value) ∪
  Finset.univ.biUnion (fun l : T.LayerIndex => rows (T.layers.get l).B)

def keepSet : Finset (Fin (T.width+D)) :=
  (coordinates T D).map (Fin.castAddEmb D) ∪ Finset.univ.map (Fin.natAddEmb T.width)

theorem covered (Dpos : 0 < D) (R : ℕ) : Restriction.Covers (model T D R) (keepSet T D) := by
  classical
  have left (i : Fin T.width) (h : i ∈ coordinates T D) : i.castAdd D ∈ keepSet T D :=
    Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i,h,rfl⟩)
  have right (i : Fin D) : i.natAdd T.width ∈ keepSet T D :=
    Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have input (a) (i : Fin T.width) (nz : T.embed a i ≠ 0) : i ∈ coordinates T D := by
    unfold coordinates
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩)))
  have pos (j : Fin D) (i : Fin T.width) (nz : T.position j.val i ≠ 0) : i ∈ coordinates T D := by
    unfold coordinates
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩)))
  constructor
  · intro a i
    induction i using Fin.addCases with
    | left i => intro hi; by_contra hn; exact hi (left i (input a i (by simpa [model, LagLift.model] using hn)))
    | right i => exact fun h => (h (right i)).elim
  · intro j i
    induction i using Fin.addCases with
    | left i => intro hi; by_contra hn; exact hi (left i (pos ⟨j%D,Nat.mod_lt _ Dpos⟩ i (by simpa [model] using hn)))
    | right i => exact fun h => (h (right i)).elim
  · intro L hl
    obtain ⟨l,lt,rfl⟩ := List.getElem_of_mem hl
    let l' : (model T D R).LayerIndex := ⟨l,lt⟩
    change Restriction.Closed ((model T D R).layers.get l') _
    rw [layer_get]
    let m := oldLayer T D R l'
    constructor
    · intro h i
      induction i using Fin.addCases with
      | left i =>
        intro hi j
        have zero (u : Fin T.width) : (T.atHead (m,h)).value i u = 0 := by
          by_contra nz
          apply hi (left i (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨(m,h),Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,nz⟩⟩))))
        induction j using Fin.addCases with
        | left u => simpa [layer, head, block] using zero u
        | right u => simp [layer, head, block]
      | right i => exact fun h => (h (right i)).elim
    · intro i
      induction i using Fin.addCases with
      | left i =>
        intro hi j
        by_contra hn
        apply hi (left i (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨m,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,by simpa [layer,LagLift.layer,padCols] using hn⟩⟩)))
      | right i => exact fun h => (h (right i)).elim

variable [LinearOrder σ] [Nonempty σ] {M : Margins} {policy : PrecisionRule} {w : ℕ}

omit [LinearOrder σ] [Nonempty σ] in
theorem fixed_le {p pa K : ℕ} (h : T.regularizer w p pa ≤ K) : T.fixedCost pa ≤ (K : ℝ≥0) := by
  change (T.fixedCost pa : ℝ) ≤ K
  unfold regularizer at h
  have pe : 0 ≤ ∑ j ∈ Finset.range w, T.energy j := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) p)).trans
    ((le_add_of_nonneg_right (T.posCost w).property).trans ((le_add_of_nonneg_right pe).trans h))

theorem width_bound (K D : ℕ) : ∃ b : ℕ, ∀ {w} (t : FiniteTransformer σ policy M w), D ≤ w →
    t.model.regularizer w t.paramBits t.attBits ≤ K → (keepSet t.model D).card ≤ b := by
  classical
  let V := K^2 * (2^K)^2
  let b := Fintype.card (Option σ)*V + D*V + (K*K)*(K*V) + K*V + D
  refine ⟨b,fun {w} t dw bound => ?_⟩
  let T := t.model
  have old {x : ℝ≥0} (hm : x ∈ T.fixedCharges t.attBits) : x ≤ K :=
    (List.le_sum_of_mem hm).trans (fixed_le T bound)
  have headBound (f : T.HeadIndex → ℝ≥0) (hm : Finset.univ.sup f ∈ T.fixedCharges t.attBits) (h) :
      f h ≤ K := (Finset.le_sup (Finset.mem_univ h)).trans (old hm)
  have pr : t.paramBits ≤ K := by exact_mod_cast (T.precision_le_cost ..).trans bound
  have depth : T.layers.length ≤ K := by exact_mod_cast old (x:=(T.layers.length : ℝ≥0)) (by simp [fixedCharges])
  have heads : T.heads ≤ K := by exact_mod_cast old (x:=(T.heads : ℝ≥0)) (by simp [fixedCharges])
  have basic {u : ℕ} {x : ℝ≥0} (h : (u : ℝ) ≤ (x : ℝ)^2 * (2^(t.paramBits) : ℝ)^2) (hx : x ≤ K) : u ≤ V := by
    have le : (x : ℝ) ≤ K := hx
    dsimp [V]
    exact_mod_cast h.trans (mul_le_mul (pow_le_pow_left₀ x.property le 2)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) pr) 2)
      (by positivity) (by positivity))
  have tokens (a) : (support (T.embed a)).card ≤ V := basic (support_bound _ (t.grid.1 a))
    ((Finset.le_sup (f:=fun a => euclidean (T.embed a)) (Finset.mem_univ a)).trans (old (by simp [fixedCharges])))
  have posCost : T.posCost w ≤ (K:ℝ≥0) := by
    change (T.posCost w : ℝ) ≤ K
    have le := bound
    change T.regularizer w _ _ ≤ _ at le
    unfold regularizer at le
    have pe : 0 ≤ ∑ j ∈ Finset.range w, T.energy j := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg (α:=ℝ) t.paramBits) (T.fixedCost t.attBits).property)).trans
      ((le_add_of_nonneg_right pe).trans le)
  have pos (i : Fin D) : (support (T.position i)).card ≤ V := basic (support_bound _ (t.grid.2.1 i (i.isLt.trans_le dw)))
    ((Finset.le_sup (f:=fun i => euclidean (T.position i)) (Finset.mem_range.mpr (i.isLt.trans_le dw))).trans posCost)
  have vals (h : T.HeadIndex) : (rows (T.atHead h).value).card ≤ K*V := by
    have spec := headBound (fun z => spectral (T.atHead z).value) (by simp [fixedCharges]) h
    have rank := headBound (fun z => ((T.atHead z).value.rank : ℝ≥0)) (by simp [fixedCharges]) h
    have rk : ((T.atHead h).value.rank : ℝ) ≤ K := by exact_mod_cast rank
    have sp : (spectral (T.atHead h).value : ℝ) ≤ K := spec
    have dy := rows_bound (T.atHead h).value (fun i j => (t.grid.2.2.2.1 h i j).2.2)
    dsimp [V]
    exact_mod_cast dy.trans (mul_le_mul rk
      (mul_le_mul (pow_le_pow_left₀ (by positivity) sp 2)
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) pr) 2)
        (by positivity) (by positivity)) (by positivity) (by positivity))
  have mlp (l : T.LayerIndex) : (rows (T.layers.get l).B).card ≤ V := basic
    (frob_rows_bound _ (t.grid.2.2.2.2 l).2.1) ((Finset.le_sup (f:=fun l : T.LayerIndex =>
      Transformer.frobenius (T.layers.get l).B) (Finset.mem_univ l)).trans (old (by simp [fixedCharges])))
  have union {ι : Type} [Fintype ι] (f : ι → Finset (Fin T.width)) (n : ℕ) (le : ∀ i, (f i).card ≤ n) :
      (Finset.univ.biUnion f).card ≤ Fintype.card ι*n :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun i _ => le i)).trans_eq (by simp))
  have left := Finset.card_union_le _ _ |>.trans (Nat.add_le_add (union _ V tokens) (union _ V pos))
  have nh : Fintype.card T.HeadIndex ≤ K*K := by simpa [HeadIndex, LayerIndex] using Nat.mul_le_mul depth heads
  have rights := (union _ (K*V) vals).trans (Nat.mul_le_mul_right _ nh)
  have last := (union _ V mlp).trans (Nat.mul_le_mul_right _ (by simpa [LayerIndex] using depth : Fintype.card T.LayerIndex ≤ K))
  have cc := Finset.card_union_le _ _ |>.trans (Nat.add_le_add
    (Finset.card_union_le _ _ |>.trans (Nat.add_le_add left rights)) last)
  apply (Finset.card_union_le _ _).trans
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at *
  exact Nat.add_le_add_right cc D

end
end Huang.PeriodicLift
