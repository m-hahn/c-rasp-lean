import Huang.ReplayExecution

namespace Huang.PeriodicLift
open Transformer Communication Replay
noncomputable section

variable {σ P : Type} [Fintype P] {T : Transformer σ} {D R k w : ℕ} (W : Window T D R k w)
variable {c : Context σ P} {o : ℕ} (hw : ∀ i, c.index i + o < w) (hk : ∀ i, c.index i < k)
include W hw hk

theorem suffix (M : Margins) (tail : List (Layer T.width T.heads)) (ls : List (Layer T.width T.heads))
    (parts : ls++tail = T.layers) {I : Type} [Fintype I] {A : I → Vec T.width} {B : I → Vec (T.width+D)}
    (cols : Correspond (c:=c) (o:=o) ls A B) (x : P → I → ℝ) :
    (safeRun c M tail (stream (before c o) A x) ↔
      safeRun c M (tail.map (layer T.position D R)) (stream (after c) B x)) ∧
    ∀ i s, dot (T.readout s) (execute c tail (stream (before c o) A x) i) =
      dot (Fin.append (T.readout s) 0) (execute c (tail.map (layer T.position D R)) (stream (after c) B x) i) := by
  induction tail generalizing ls I with
  | nil =>
    exact ⟨Iff.rfl,fun i s => read_stream W hw ls [] parts cols x _ (Or.inl ⟨s,rfl⟩) i⟩
  | cons L rest ih =>
    let l : T.LayerIndex := ⟨ls.length,by rw [← parts]; simp⟩
    have hl : T.layers.get l = L := by simp [l, List.get_eq_getElem, ← parts]
    have hp : (ls++[L])++rest = T.layers := by simpa using parts
    have hc := next_columns L R (residue c) l hl cols
    have coef := next_coeff W hw hk ls cols x L rest parts l hl
    have sc := safe W hw hk ls cols x L rest parts l hl M
    have recurse := ih (ls++[L]) hp hc (nextCoeff L (before c o) A c x)
    simp only [List.map_cons, safeRun, execute, List.foldl_cons, Replay.next, ← coef]
    exact ⟨and_congr sc recurse.1,recurse.2⟩

theorem compare [Fintype σ] (M : Margins) :
    (safeRun c M T.layers (initial c o T) ↔
      safeRun c M (model T D R).layers (initial c 0 (model T D R))) ∧
    ∀ i s, readScores c o T i s = readScores c 0 (model T D R) i s := by
  classical
  let A := T.embed
  let B (a : Option σ) := Fin.append (A a) (0 : Vec D)
  let x (i : P) (a : Option σ) : ℝ := if a = c.token i then 1 else 0
  have ha : initial c o T = stream (before c o) A x := by
    funext i a
    simp [initial, stream, before, mix, A, x, ite_mul, add_comm, Nat.add_comm]
  have hb : initial c 0 (model T D R) = stream (after c) B x := by
    funext i a
    simp only [initial, stream, mix, B, x, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.add_apply, zero_add]
    exact add_comm _ _
  have cs (a : Option σ) : Column T D (before c o) (phase (D:=D) c) [] (A a) (B a) :=
    Column.first _ (Or.inl ⟨a,rfl⟩)
  rw [ha,hb]
  obtain ⟨hs,ho⟩ := suffix W hw hk M T.layers [] rfl cs x
  exact ⟨hs,fun i s => by simpa only [readScores, ha, hb] using ho i s⟩

variable [Fintype σ] [LinearOrder σ] [Nonempty σ]
omit [Fintype P] hw hk

theorem valid (M : Margins) (hd : 0 < T.width) (kw : k ≤ w) (v : T.ValidThrough M w) :
    (model T D R).ValidThrough M k := by
  apply (validThrough_iff _ (show 0 < T.width+D by omega) _ _).mpr
  intro l r sz inside a b hv
  obtain ⟨hs,hg⟩ := (validThrough_iff T hd M w).mp v l r sz (inside.trans kw) a b hv
  let ctx := Context.split a b
  have idx (i : Fin l ⊕ Fin r) : ctx.index i < k := by
    cases i with
    | inl i => change i.val < k; have := i.isLt; omega
    | inr i => change l+i.val < k; have := i.isLt; omega
  obtain ⟨ss,rs⟩ := compare W (o:=0) (fun i => by simpa only [Nat.add_zero] using (idx i).trans_le kw) idx M
  exact ⟨ss.mp hs,fun i => (funext (rs i)) ▸ hg i⟩

theorem fit (M : Margins) (x : Word σ) (hx : length x ≤ k) (o : ℕ) (inside : o+length x ≤ w) :
    T.eval o x = (model T D R).eval 0 x := by
  apply eval_eq_of_readScores
  intro l r size a b i s
  let ctx := Context.split a b
  have idx (i : Fin l ⊕ Fin r) : ctx.index i < length x := by
    cases i with
    | inl i => change i.val < length x; have := i.isLt; omega
    | inr i => change l+i.val < length x; have := i.isLt; omega
  exact (compare W (c:=ctx) (o:=o) (fun i => by have := idx i; omega) (fun i => (idx i).trans_le hx) M).2 i s

omit W in
/-- Reverse translation through the test window. The explicit witness retains
the source residual width in addition to the residue coordinates. -/
theorem witness (M : Margins) {policy : PrecisionRule} (t : FiniteTransformer σ policy M w)
    (test : k ≤ w) (dpos : 0 < t.model.width) (hD : 0 < D) (dle : D ≤ w) (rle : R ≤ w)
    (periodic : t.model.ProductsPeriodicThrough D k w)
    (localRaw : ∀ h j, R ≤ j → j < w → t.model.raw h j = 0) :
    let S := model t.model D R
    LimitParameters .separate S ∧ S.ValidThrough M k ∧ (windows σ policy M).Fits t (S.eval 0) k := by
  let win : Window t.model D R k w := ⟨hD,t.invariant,periodic,t.ordinary,localRaw⟩
  exact ⟨parameters _ D R hD dle rle t.grid t.logits, valid win M dpos test t.margins,
    fun x hx o ho => fit win M x hx o ho⟩

end
end Huang.PeriodicLift
