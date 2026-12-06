import Huang.CRASPTransformer

namespace Huang.CRASP
open Communication Transformer
noncomputable section

private def splitOrder {l r : ℕ} (a : Fin l → Option σ) (b : Fin r → Option σ) :
    (Fin l ⊕ Fin r) ≃ Fin (Context.split a b).size := finSumFinEquiv

private theorem index_split {l r : ℕ} (a : Fin l → Option σ) (b : Fin r → Option σ) (j) :
    ((splitOrder a b) j).val = (Context.split a b).index j := by cases j <;> rfl

theorem split_frame {σ} [Nonempty σ] {l r : ℕ} (a : Fin l → Option σ) (b : Fin r → Option σ)
    (valid : ValidSplit a b) : ∃ w : ℕ → σ, Nonempty (Frame (Context.split a b) w) := by
  let c := Context.split a b
  let E := splitOrder a b
  let w (i : ℕ) := if h : i < c.size then (c.token (E.symm ⟨i,h⟩)).getD (Classical.arbitrary σ) else Classical.arbitrary σ
  have sos (j) : c.token j = none ↔ c.index j = 0 := by
    cases j with | inl i => exact valid.1 i | inr i => exact valid.2 i
  refine ⟨w,⟨⟨E,index_split a b,fun j => ?_⟩⟩⟩
  have hj : c.index j < c.size := index_split a b j ▸ (E j).isLt
  have inv : E.symm ⟨c.index j,hj⟩ = j := by
    apply E.injective
    simp only [Equiv.apply_symm_apply]
    exact Fin.ext (index_split a b j).symm
  change c.token j = token w (c.index j)
  by_cases z : c.index j = 0
  · simpa [token,z] using (sos j).mpr z
  · have nz := mt (sos j).mp z
    cases e : c.token j <;> simp_all [token,w]

theorem indicator_winner {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ] (target : σ) :
    winner (fun s => if s=target then 1 else 0) = target := by
  have best := winner_max (fun s => if s=target then 1 else 0) target
  by_contra ne
  norm_num [ne] at best

private theorem margin_le_one {n : ℕ} (hn : 0 < n) : margins.decision n ≤ 1 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [margins,Margins.decision,pow_one,div_le_one (by positivity : 0 < (n:ℝ))]
  linarith

variable {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ] {np : Prop} {xs : List (Stream σ)}
variable (t : Tape σ np xs) (out : Fin xs.length) (yes no : σ) (ne : yes ≠ no)
variable (decision : (ℕ → σ) → ℕ → Bool) (val : xs.get out = fun u j => bit (decision u j))

include ne val in
theorem Tape.valid (k : ℕ) : (t.model out yes no).ValidThrough margins k := by
  apply (validThrough_iff _ (show 0 < xs.length+2 by omega) _ _).mpr
  intro l r sz _ a b valid
  obtain ⟨u,⟨F⟩⟩ := split_frame a b valid
  obtain ⟨safe,scores⟩ := t.run out yes no ne decision val F
  refine ⟨safe,fun i => ?_⟩
  rw [funext (scores i)]
  unfold outputGap
  rw [indicator_winner]
  intro j hj
  simpa only [if_pos rfl,if_neg hj,sub_zero] using margin_le_one sz

omit [Fintype σ] [LinearOrder σ] [Nonempty σ] in
theorem letters_token (x : Word σ) (fallback : σ) (j : ℕ) (hj : j < length x) :
    tokenAt x j = token (letters x fallback) j := by
  by_cases h : j=0
  · simp [tokenAt,token,h]
  · have lt : j-1 < x.length := by unfold length at hj; omega
    simp [tokenAt,token,letters,h,List.getElem?_eq_getElem lt]

include ne val in
theorem Tape.eval (x : Word σ) (fallback : σ) (i : Fin (length x)) :
    (t.model out yes no).eval 0 x i = if decision (letters x fallback) i.val then yes else no := by
  let T := t.model out yes no
  let m := length x
  let l := m/2
  let r := m-l
  have size : l+r=m := by dsimp [l,r]; omega
  let a := fun j : Fin l => tokenAt x j.val
  let b := fun j : Fin r => tokenAt x (l+j.val)
  let c := Context.split a b
  let w := letters x fallback
  let F : Frame c w := ⟨splitOrder a b,index_split a b,fun j => by
    cases j with
    | inl i => exact letters_token x fallback _ (by change _ < m; have := i.isLt; omega)
    | inr i => exact letters_token x fallback _ (by change _ < m; have := i.isLt; omega)⟩
  have scores := (t.run out yes no ne decision val F).2
  have values (j : Fin l ⊕ Fin r) : (fun s => (Sum.elim ((T.scores s).left m 0 a)
      ((T.scores s).right 0 a b)) j) = fun s => if s=(if decision w (c.index j) then yes else no) then 1 else 0 := by
    funext s
    rw [← size,← Context.eval_split,eval_scores]
    exact scores j s
  change winner (fun s => if hi : i.val < l then _ else _) = _
  split
  · rename_i h
    change winner (fun s => (T.scores s).left m 0 a ⟨i.val,h⟩) = _
    exact (congrArg winner (values (Sum.inl ⟨i.val,h⟩))).trans (indicator_winner _)
  · rename_i h
    have hr : i.val-l < r := by have hi : i.val < m := i.isLt; omega
    apply ((congrArg winner (values (Sum.inr ⟨i.val-l,hr⟩))).trans (indicator_winner _)).trans
    change (if decision w (l+(i.val-l)) then yes else no) = _
    rw [show l+(i.val-l)=i.val by omega]

end
end Huang.CRASP
