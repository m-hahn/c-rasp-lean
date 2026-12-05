import Huang.Sparse

/-! Drop residual coordinates which are zero throughout a run, and MLP units
which have no parameters. Store the restricted bilinear score matrix as Q
with K equal to the identity. -/
namespace Huang.Restriction
open Transformer Communication Sparse
noncomputable section

def idx {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) : Fin n := S.orderEmbOfFin rfl i

def keep {n : ℕ} (S : Finset (Fin n)) (u : Vec n) : Vec S.card := fun i => u (idx S i)

def Supported {n : ℕ} (S : Finset (Fin n)) (u : Vec n) := ∀ i, i ∉ S → u i = 0

theorem sum_keep {d : ℕ} (S : Finset (Fin d)) (u : Vec d) (hu : Supported S u) :
    ∑ i, u (idx S i) = ∑ i, u i := by
  calc
    _ = ∑ i ∈ Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding, u i := by rw [Finset.sum_map]; rfl
    _ = ∑ i ∈ S, u i := by rw [Finset.map_orderEmbOfFin_univ]
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hu i hi)

theorem dot_keep {d : ℕ} (S : Finset (Fin d)) (u v : Vec d) (h : ∀ i, i ∉ S → u i*v i = 0) :
    dot (keep S u) (keep S v) = dot u v := sum_keep S _ h

def sub {a b : ℕ} (A : Mat a b) (S : Finset (Fin a)) (U : Finset (Fin b)) : Mat S.card U.card :=
  A.submatrix (idx S) (idx U)

theorem sub_vec {a b : ℕ} (A : Mat a b) (S : Finset (Fin a)) (U : Finset (Fin b))
    (v : Vec b) (hv : Supported U v) : (sub A S U).mulVec (keep U v) = keep S (A.mulVec v) := by
  funext i
  exact dot_keep U (A (idx S i)) v (fun j hj => by rw [hv j hj, mul_zero])

def head {d} (S : Finset (Fin d)) (a : AttentionHead d) : AttentionHead S.card where
  key := 1
  query := sub (a.key.transpose*a.query) S S
  value := sub a.value S S
  spec := a.spec

def layer {d H} (S : Finset (Fin d)) (L : Layer d H) : Layer S.card H where
  heads h := head S (L.heads h)
  hidden := L.activeUnits.card
  A := sub L.A L.activeUnits S
  bias := keep L.activeUnits L.bias
  B := sub L.B S L.activeUnits
  activation u := L.activation (idx L.activeUnits u)

def model {σ} (T : Transformer σ) (S : Finset (Fin T.width)) : Transformer σ where
  width := S.card
  heads := T.heads
  embed a := keep S (T.embed a)
  position j := keep S (T.position j)
  layers := T.layers.map (layer S)
  readout a := keep S (T.readout a)

def Closed {d H} (L : Layer d H) (S : Finset (Fin d)) :=
  (∀ h i, i ∉ S → ∀ j, (L.heads h).value i j = 0) ∧ ∀ i, i ∉ S → ∀ j, L.B i j = 0

theorem inactive_column {d H} (L : Layer d H) (u : Fin L.hidden) (hu : u ∉ L.activeUnits) (i : Fin d) :
    L.B i u = 0 := by
  by_contra hn
  exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Or.inr ⟨i,hn⟩)⟩)

variable {σ P : Type} [Fintype P] (c : Context σ P) {d H : ℕ} (S : Finset (Fin d)) (L : Layer d H)
variable (s : P → Vec d) (hs : ∀ i, Supported S (s i)) (closed : Closed L S)

include hs
omit [Fintype P] in
theorem score (h : Fin H) (i j : P) :
    (layer S L).score c (fun j => keep S (s j)) h i j = L.score c s h i j := by
  simp only [Layer.score, layer, head, Matrix.one_mulVec, sub_vec _ _ _ _ (hs i)]
  rw [dot_keep S _ _ (fun t ht => by rw [hs j t ht, zero_mul])]
  change s j ⬝ᵥ ((L.heads h).key.transpose*(L.heads h).query).mulVec (s i) + _ = _ ⬝ᵥ _ + _
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem resid (i : P) : (layer S L).resid c (fun j => keep S (s j)) i = keep S (L.resid c s i) := by
  have scores (h : Fin H) : (layer S L).score c (fun j => keep S (s j)) h = L.score c s h :=
    funext fun i => funext (score c S L s hs h i)
  funext a
  change s i (idx S a) + _ = s i (idx S a) + _
  apply congrArg (s i (idx S a) + ·)
  apply Finset.sum_congr rfl
  intro h _
  rw [scores h]
  apply congrArg (average _)
  funext j
  exact congrFun (sub_vec (L.heads h).value S S (s j) (hs j)) a

include closed
theorem resid_supported (i : P) : Supported S (L.resid c s i) := by
  intro a ha
  have zero (h : Fin H) (j : P) : (L.heads h).value.mulVec (s j) a = 0 := by
    simp [Matrix.mulVec, dotProduct, closed.1 h a ha]
  simp [Layer.resid, hs i a ha, zero, average]

theorem gate (i : P) (j : Fin L.activeUnits.card) :
    (layer S L).gate c (fun j => keep S (s j)) i j = L.gate c s i (idx L.activeUnits j) := by
  unfold Layer.gate
  rw [resid c S L s hs]
  apply congrArg (_+·)
  exact dot_keep S _ _ (fun a ha => by rw [resid_supported c S L s hs closed i a ha, mul_zero])

theorem next (i : P) : (layer S L).next c (fun j => keep S (s j)) i = keep S (L.next c s i) := by
  funext a
  change _ = L.next c s i (idx S a)
  unfold Layer.next
  rw [resid c S L s hs]
  apply congrArg (L.resid c s i (idx S a) + ·)
  let z (u : Fin L.hidden) : ℝ := match L.activation u with
    | .relu => max 0 (L.gate c s i u)
    | .step => if 0 < L.gate c s i u then 1 else 0
  have ez (u : Fin L.activeUnits.card) : (match (layer S L).activation u with
      | .relu => max 0 ((layer S L).gate c (fun j => keep S (s j)) i u)
      | .step => if 0 < (layer S L).gate c (fun j => keep S (s j)) i u then 1 else 0) =
      keep L.activeUnits z u := by rw [gate c S L s hs closed]; rfl
  calc
    _ = dot (keep L.activeUnits (L.B (idx S a))) (keep L.activeUnits z) := congrArg (dot _) (funext ez)
    _ = _ := dot_keep L.activeUnits _ _ (fun j hj => by rw [inactive_column L j hj, zero_mul])

theorem next_supported (i : P) : Supported S (L.next c s i) := by
  intro a ha
  simp [Layer.next, resid_supported c S L s hs closed i a ha, dot, closed.2 a ha]

theorem safe (M : Margins) (v : L.Safe c M s) : (layer S L).Safe c M (fun j => keep S (s j)) := by
  exact ⟨fun h i j le => by rw [score c S L s hs]; exact v.1 h i j le,
    fun u hu i => by rw [gate c S L s hs closed]; exact v.2 _ hu i⟩

omit hs closed
theorem run (M : Margins) (ls : List (Layer d H)) (s : P → Vec d) (hs : ∀ i, Supported S (s i))
    (ok : ∀ L ∈ ls, Closed L S) :
    (safeRun c M ls s → safeRun c M (ls.map (layer S)) (fun j => keep S (s j))) ∧
    (∀ i, execute c (ls.map (layer S)) (fun j => keep S (s j)) i = keep S (execute c ls s i)) ∧
      ∀ i, Supported S (execute c ls s i) := by
  induction ls generalizing s with
  | nil => exact ⟨id,fun _ => rfl,hs⟩
  | cons L tail ih =>
    have cl := ok L List.mem_cons_self
    have eq := funext (next c S L s hs cl)
    have rec := ih (L.next c s) (next_supported c S L s hs cl) (fun u hu => ok u (List.mem_cons_of_mem _ hu))
    simp only [safeRun, execute, List.map_cons, List.foldl_cons, eq]
    exact ⟨fun h => ⟨safe c S L s hs cl M h.1,rec.1 h.2⟩,rec.2⟩

structure Covers (T : Transformer σ) (S : Finset (Fin T.width)) : Prop where
  tokens : ∀ a, Supported S (T.embed a)
  positions : ∀ i, Supported S (T.position i)
  layers : ∀ L ∈ T.layers, Closed L S

variable {T : Transformer σ} {set : Finset (Fin T.width)} (covers : Covers T set)
include covers

theorem compare (o : ℕ) (M : Margins) :
    (safeRun c M T.layers (initial c o T) →
      safeRun c M (model T set).layers (initial c o (model T set))) ∧
      ∀ i s, readScores c o (model T set) i s = readScores c o T i s := by
  have supported (i) : Supported set (initial c o T i) := by
    intro a ha
    simp [initial, covers.tokens _ a ha, covers.positions _ a ha]
  obtain ⟨safe,eq,supp⟩ := run c set M _ _ supported covers.layers
  refine ⟨safe,fun i s => ?_⟩
  change dot (keep set (T.readout s)) (execute c (T.layers.map (layer set)) (fun j => keep set (initial c o T j)) i) = _
  rw [eq]
  exact dot_keep set _ _ (fun j hj => by rw [supp i j hj,mul_zero])

variable [Fintype σ] [LinearOrder σ] [Nonempty σ]
omit [Fintype P]

theorem valid (M : Margins) {w : ℕ} (width : 0 < T.width) (v : T.ValidThrough M w) :
    (model T set).ValidThrough M w := by
  by_cases small : set.card = 0
  · intro l r sz inside a b hv
    let ctx := Context.split a b
    have empty (s : σ) : (model T set).scores s = .const 0 := by
      unfold scores linear
      generalize ht : List.finRange (model T set).width = ls
      have len := congrArg List.length ht
      simp only [List.length_finRange, model, small] at len
      obtain rfl : ls = [] := List.eq_nil_of_length_eq_zero len.symm
      rfl
    obtain ⟨_,hl,hr⟩ := v l r sz inside a b hv
    have logits (s i) := (eval_scores ctx 0 (model T set) i s).trans
      ((compare ctx covers 0 M).2 i s) |>.trans (eval_scores ctx 0 T i s).symm
    have scores' (s i) := (congrFun (Context.eval_split a b 0 ((model T set).scores s)) i).symm.trans
      ((logits s i).trans (congrFun (Context.eval_split a b 0 (T.scores s)) i))
    exact ⟨fun s => by rw [empty]; trivial,
      fun i => (funext (fun s => scores' s (.inl i))).symm ▸ hl i,
      fun i => (funext (fun s => scores' s (.inr i))).symm ▸ hr i⟩
  · apply (validThrough_iff _ (show 0 < set.card by omega) _ _).mpr
    intro l r sz inside a b hv
    obtain ⟨hs,hg⟩ := (validThrough_iff T width M w).mp v l r sz inside a b hv
    obtain ⟨ss,rs⟩ := compare (Context.split a b) covers 0 M
    exact ⟨ss hs,fun i => (funext (rs i)).symm ▸ hg i⟩

theorem eval (M : Margins) (x : Word σ) (o : ℕ) : (model T set).eval o x = T.eval o x :=
  eval_eq_of_readScores _ _ _ _ _ (fun _ _ _ a b => (compare (Context.split a b) covers o M).2)

end
end Huang.Restriction
