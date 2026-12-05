import Huang.Layers
import Huang.Precision

/-! Implement local relative-position scores by ordinary matrix attention on
a physical window. The auxiliary one-hot coordinate persists across layers. -/
namespace Huang.LagLift
open Communication Transformer
noncomputable section

def block {a b d e} (A : Mat a b) (B : Mat d e) : Mat (a+d) (b+e) :=
  Fin.append (fun i => Fin.append (A i) 0) (fun i => Fin.append 0 (B i))

def padRows {a b} (A : Mat a b) (w : ℕ) : Mat a (b+w) := fun i => Fin.append (A i) 0

def padCols {a b} (B : Mat a b) (w : ℕ) : Mat (a+w) b := Fin.append B 0

theorem dot_append {a b} (x u : Vec a) (y v : Vec b) :
    dot (Fin.append x y) (Fin.append u v) = dot x u + dot y v := by
  unfold dot
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem block_mul {a b d e} (A : Mat a b) (B : Mat d e) (u : Vec b) (v : Vec e) :
    (block A B).mulVec (Fin.append u v) = Fin.append (A.mulVec u) (B.mulVec v) := by
  funext i
  induction i using Fin.addCases with
  | left i => change dot ((block A B) _) _ = _
              simp only [block, Fin.append_left, Fin.append_right, dot_append]
              simp [dot, Matrix.mulVec, dotProduct]
  | right i => change dot ((block A B) _) _ = _
               simp only [block, Fin.append_left, Fin.append_right, dot_append]
               simp [dot, Matrix.mulVec, dotProduct]

def marker (w j : ℕ) : Vec w := fun i => if i.val = j then 1 else 0

def band (w : ℕ) (f : ℕ → ℝ) : Mat w w :=
  fun i j => if i ≤ j then f (j.val-i.val) else 0

theorem marker_read {w k q : ℕ} (hk : k < w) (hq : q < w) (le : k ≤ q) (f : ℕ → ℝ) :
    dot (marker w k) ((band w f).mulVec (marker w q)) = f (q-k) := by
  let a : Fin w := ⟨k,hk⟩
  let b : Fin w := ⟨q,hq⟩
  have eq {j : Fin w} : marker w j.val = Pi.single j 1 := by
    funext i
    simp [marker, Pi.single_apply, Fin.ext_iff]
  change dot (marker w a.val) ((band w f).mulVec (marker w b.val)) = _
  rw [eq, eq]
  change Pi.single a (1:ℝ) ⬝ᵥ _ = _
  rw [single_dotProduct, Matrix.mulVec_single]
  simp [band, a, b, le]

def head {d} (w : ℕ) (h : AttentionHead d) : AttentionHead (d+w) where
  key := block h.key 1
  query := block h.query (band w h.spec.position)
  value := block h.value 0
  spec := { precision := h.spec.precision, position := fun _ => 0, radius := 0, local' := by simp }

def layer {d H} (w : ℕ) (L : Layer d H) : Layer (d+w) H where
  hidden := L.hidden
  heads h := head w (L.heads h)
  A := padRows L.A w
  bias := L.bias
  B := padCols L.B w
  activation := L.activation

def model {σ} (w : ℕ) (T : Transformer σ) : Transformer σ where
  width := T.width+w
  heads := T.heads
  embed a := Fin.append (T.embed a) 0
  position j := Fin.append (T.position j) (marker w j)
  layers := T.layers.map (layer w)
  readout s := Fin.append (T.readout s) 0

variable {σ P : Type} [Fintype P] (c : Context σ P) (o w : ℕ) {d H : ℕ}
def extend (s : P → Vec d) (i : P) := Fin.append (s i) (marker w (o+c.index i))

omit [Fintype P] in
theorem score_eq (L : Layer d H) (s : P → Vec d) (inside : ∀ i, o+c.index i < w)
    (h : Fin H) (i j : P) (le : c.index j ≤ c.index i) :
    (layer w L).score c (extend c o w s) h i j = L.score c s h i j := by
  simp only [Layer.score, layer, head, extend, block_mul, Matrix.one_mulVec, dot_append, add_zero]
  rw [marker_read (inside j) (inside i) (by omega), Nat.add_sub_add_left]

omit [Fintype P] in
theorem weights_eq (L : Layer d H) (s : P → Vec d) (inside : ∀ i, o+c.index i < w)
    (h : Fin H) (i : P) :
    c.weights ((layer w L).heads h).spec.precision ((layer w L).score c (extend c o w s) h) i =
      c.weights (L.heads h).spec.precision (L.score c s h) i := by
  funext j
  by_cases le : c.index j ≤ c.index i
  · simp only [Context.weights, le, if_true, score_eq c o w L s inside h i j le]; rfl
  · simp [Context.weights, le]

theorem resid_eq (L : Layer d H) (s : P → Vec d) (inside : ∀ i, o+c.index i < w) :
    (layer w L).resid c (extend c o w s) = extend c o w (L.resid c s) := by
  funext i a
  unfold Layer.resid
  simp only [weights_eq c o w L s inside]
  induction a using Fin.addCases with
  | left a =>
    simp only [extend, layer, head, block_mul, Fin.append_left]
  | right a =>
    simp [extend, layer, head, block_mul, average, Fin.append_right]

theorem gate_eq (L : Layer d H) (s : P → Vec d) (inside : ∀ i, o+c.index i < w)
    (i : P) (u : Fin L.hidden) :
    (layer w L).gate c (extend c o w s) i u = L.gate c s i u := by
  unfold Layer.gate
  rw [resid_eq c o w L s inside]
  change L.bias u + dot (Fin.append (L.A u) 0) (Fin.append _ _) = _
  rw [dot_append]
  simp [dot]

theorem next_eq (L : Layer d H) (s : P → Vec d) (inside : ∀ i, o+c.index i < w) :
    (layer w L).next c (extend c o w s) = extend c o w (L.next c s) := by
  funext i a
  unfold Layer.next
  simp only [resid_eq c o w L s inside, gate_eq c o w L s inside]
  induction a using Fin.addCases with
  | left a => simp [extend, layer, padCols, Layer.next]
  | right a => simp [extend, layer, padCols, dot]

theorem safe_iff (L : Layer d H) (s : P → Vec d) (inside : ∀ i, o+c.index i < w) (M : Margins) :
    (layer w L).Safe c M (extend c o w s) ↔ L.Safe c M s := by
  constructor
  · rintro ⟨ha,hg⟩
    exact ⟨fun h i j le => by simpa only [score_eq c o w L s inside h i j le] using ha h i j le,
      fun u hu i => by simpa only [gate_eq c o w L s inside] using hg u hu i⟩
  · rintro ⟨ha,hg⟩
    exact ⟨fun h i j le => by rw [score_eq c o w L s inside h i j le]; exact ha h i j le,
      fun u hu i => by rw [gate_eq c o w L s inside]; exact hg u hu i⟩

theorem execute_eq (ls : List (Layer d H)) (s : P → Vec d) (inside : ∀ i, o+c.index i < w) :
    execute c (ls.map (layer w)) (extend c o w s) = extend c o w (execute c ls s) := by
  induction ls generalizing s with
  | nil => rfl
  | cons L ls ih => simp only [execute, List.map_cons, List.foldl_cons, next_eq c o w L s inside]; exact ih _

theorem safeRun_iff (ls : List (Layer d H)) (s : P → Vec d) (inside : ∀ i, o+c.index i < w) (M : Margins) :
    safeRun c M (ls.map (layer w)) (extend c o w s) ↔ safeRun c M ls s := by
  induction ls generalizing s with
  | nil => rfl
  | cons L ls ih => simp only [List.map_cons, safeRun, safe_iff c o w L s inside, next_eq c o w L s inside, ih]

omit [Fintype P] in
theorem initial_eq (T : Transformer σ) : initial c o (model w T) = extend c o w (initial c o T) := by
  funext i a
  induction a using Fin.addCases with
  | left a => simp [initial, model, extend]
  | right a => simp [initial, model, extend]

theorem read_eq (T : Transformer σ) (inside : ∀ i, o+c.index i < w) (i : P) (s : σ) :
    readScores c o (model w T) i s = readScores c o T i s := by
  unfold readScores
  rw [initial_eq]
  change dot (Fin.append (T.readout s) 0) (execute c (T.layers.map (layer w)) _ i) = _
  rw [execute_eq c o w _ _ inside]
  unfold extend
  rw [dot_append]
  simp [dot]

variable [Fintype σ] [LinearOrder σ] [Nonempty σ]

theorem valid (T : Transformer σ) (hd : 0 < T.width) (M : Margins) (v : T.ValidThrough M w) :
    (model w T).ValidThrough M w := by
  apply (validThrough_iff _ (show 0 < T.width + w by omega) _ _).mpr
  intro l r pos hw x y hv
  obtain ⟨hl,ho⟩ := (validThrough_iff T hd M w).mp v l r pos hw x y hv
  let ctx := Context.split x y
  have inside (i) : 0+ctx.index i < w := by
    rcases i with i|i <;> simp only [ctx, Context.split_index, Sum.elim_inl, Sum.elim_inr, zero_add] <;> have := i.isLt <;> omega
  constructor
  · rw [initial_eq]
    exact (safeRun_iff ctx 0 w _ _ inside M).mpr hl
  · intro i
    have eq := funext (read_eq ctx 0 w T inside i)
    exact eq.symm ▸ ho i

theorem eval (T : Transformer σ) (x : Word σ) (o : ℕ) (inside : o + length x ≤ w) :
    (model w T).eval o x = T.eval o x := by
  apply Transformer.eval_eq_of_readScores
  intro l r sz a b i s
  apply read_eq
  rintro (j|j) <;> simp only [Context.split_index, Sum.elim_inl, Sum.elim_inr] <;> have := j.isLt <;> omega

end
end Huang.LagLift
