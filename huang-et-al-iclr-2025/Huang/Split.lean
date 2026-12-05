import Huang.Model

namespace Huang
noncomputable section

def joined {σ : Type} {N : ℕ} (a : Fin (N-1) → σ) (b : Fin N → σ) : Word σ :=
  List.ofFn a ++ List.ofFn b

theorem joined_length {σ : Type} {N : ℕ} (hn : 0 < N) (a : Fin (N-1) → σ) (b : Fin N → σ) :
    length (joined a b) = 2*N := by simp [joined, length]; omega

def suffixPosition {σ : Type} {N : ℕ} (a : Fin (N-1) → σ) (b : Fin N → σ) (i : Fin N) :
    Fin (length (joined a b)) :=
  ⟨N+i.val, by rw [joined_length (by have := i.isLt; omega)]; have := i.isLt; omega⟩

private theorem prefix_at {σ : Type} {N} (a : Fin (N-1) → σ) (b : Fin N → σ) (j : Fin N) :
    tokenAt (joined a b) j.val = prefixToken a j := by
  by_cases zero : j.val = 0
  · simp [tokenAt, prefixToken, zero]
  have lt : j.val-1 < N-1 := by have := j.isLt; omega
  simp [tokenAt, joined, prefixToken, zero, List.getElem?_append_left (by simpa using lt :
    j.val-1 < (List.ofFn a).length), List.getElem?_ofFn, lt]

private theorem suffix_at {σ : Type} {N} (a : Fin (N-1) → σ) (b : Fin N → σ) (j : Fin N) :
    tokenAt (joined a b) (N+j.val) = some (b j) := by
  have hn := j.isLt
  have ge : (List.ofFn a).length ≤ N+j.val-1 := by simp; omega
  simp [tokenAt, joined, show N+j.val ≠ 0 by omega, List.getElem?_append_right ge, List.getElem?_ofFn,
    show N+j.val-1-(N-1) = j.val by omega, hn]; omega

private theorem right_congr {σ : Type} (e : Expr σ) {l r l' r' : ℕ} (hl : l = l') (hr : r = r')
    {x : Fin l → Option σ} {x' : Fin l' → Option σ} {y : Fin r → Option σ} {y' : Fin r' → Option σ}
    (hx : ∀ j j', j.val = j'.val → x j = x' j') (hy : ∀ j j', j.val = j'.val → y j = y' j')
    {i : Fin r} {i' : Fin r'} (hi : i.val = i'.val) : e.right 0 x y i = e.right 0 x' y' i' := by
  subst l' r'
  rw [funext (fun j => hx j j rfl), funext (fun j => hy j j rfl), Fin.ext hi]

theorem predictRight_eq_eval {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ]
    (T : Transformer σ) {N : ℕ} (a : Fin (N-1) → σ) (b : Fin N → σ) (i : Fin N) :
    predictRight T N a b i = T.eval 0 (joined a b) (suffixPosition a b i) := by
  have hn := i.isLt
  have len := joined_length (by omega) a b
  let m := length (joined a b)
  have cut : m/2 = N := by dsimp [m]; omega
  have rest : m-m/2 = N := by dsimp [m]; omega
  unfold Transformer.eval
  dsimp only [suffixPosition]
  unfold predictRight
  apply congrArg winner
  funext s
  rw [dif_neg (show ¬N+i.val < length (joined a b)/2 by omega)]
  apply right_congr _ cut.symm rest.symm
  · intro j j' he
    simpa only [← he] using (prefix_at a b j).symm
  · intro j j' he
    dsimp only [Function.comp_apply]
    change length (joined a b)/2 = N at cut
    exact (suffix_at a b j).symm.trans (congrArg (tokenAt (joined a b)) (by omega))
  · change i.val = N + i.val - length (joined a b)/2
    dsimp [m] at cut; omega

end
end Huang
