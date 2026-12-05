import Huang.Execution

namespace Huang
open Communication
open scoped NNReal
noncomputable section

namespace Layer
variable {d H : ℕ} {σ P : Type} [Fintype P]
variable (L : Layer d H) (c : Context σ P)

def score (s : P → Vec d) (h : Fin H) (i j : P) :=
  dot ((L.heads h).key.mulVec (s j)) ((L.heads h).query.mulVec (s i)) +
    (L.heads h).spec.position (c.index i-c.index j)

def resid (s : P → Vec d) (i : P) (a : Fin d) : ℝ :=
  s i a + ∑ h, average (c.weights (L.heads h).spec.precision (L.score c s h) i)
    (fun j => (L.heads h).value.mulVec (s j) a)

def gate (s : P → Vec d) (i : P) (u : Fin L.hidden) := L.bias u + dot (L.A u) (L.resid c s i)

def next (s : P → Vec d) (i : P) (a : Fin d) :=
  L.resid c s i a + dot (L.B a) (fun u => match L.activation u with
    | .relu => max 0 (L.gate c s i u)
    | .step => if 0 < L.gate c s i u then 1 else 0)

def Safe (M : Margins) (s : P → Vec d) :=
  (∀ h i j, c.index j ≤ c.index i → HeadSpec.AwayFromBoundaries (L.heads h).spec.precision M.η (L.score c s h i j)) ∧
  ∀ u, L.activation u = .step → ∀ i, M.decision c.size ≤ |L.gate c s i u|

end Layer

namespace Transformer
variable {d H : ℕ} {σ P : Type} [Fintype P] (c : Context σ P) (o : ℕ)

def headExpr (a : AttentionHead d) (x : Fin d → Expr σ) (i : Fin d) : Expr σ :=
  .att a.spec (fun j => linear (a.key j) x) (fun j => linear (a.query j) x) (linear (a.value i) x)

def resExpr (L : Layer d H) (x : Fin d → Expr σ) (i : Fin d) :=
  (List.finRange H).foldr (fun h acc => .add (headExpr (L.heads h) x i) acc) (x i)

def gateExpr (L : Layer d H) (x : Fin d → Expr σ) (j : Fin L.hidden) :=
  Expr.add (.const (L.bias j)) (linear (L.A j) (resExpr L x))

def hiddenExpr (L : Layer d H) (x : Fin d → Expr σ) (j : Fin L.hidden) :=
  match L.activation j with
  | .relu => Expr.relu (gateExpr L x j)
  | .step => Expr.step (gateExpr L x j)

theorem layer_eq (L : Layer d H) (x : Fin d → Expr σ) (i : Fin d) :
    layer L x i = .add (resExpr L x i) (linear (L.B i) (hiddenExpr L x)) := rfl

def state (x : Fin d → Expr σ) (i : P) (a : Fin d) := c.eval o (x a) i

theorem eval_res (L : Layer d H) (x : Fin d → Expr σ) (a : Fin d) (i : P) :
    c.eval o (resExpr L x a) i = L.resid c (state c o x) i a := by
  let value : Fin H → ℝ := fun h => average (c.weights (L.heads h).spec.precision (L.score c (state c o x) h) i)
    (fun j => (L.heads h).value.mulVec (state c o x j) a)
  have he (h : Fin H) : c.eval o (headExpr (L.heads h) x a) i = value h := by
    have row (v : Vec d) : c.eval o (linear v x) = fun j => dot v (state c o x j) :=
      funext (fun j => c.eval_linear o v x j)
    simp only [headExpr, Context.eval, row, Context.score, value, Layer.score]
    rfl
  have aux (hs : List (Fin H)) : c.eval o (hs.foldr (fun h acc => .add (headExpr (L.heads h) x a) acc) (x a)) i =
      c.eval o (x a) i + (hs.map value).sum := by
    induction hs with
    | nil => simp
    | cons h hs ih => simp only [List.foldr_cons, Context.eval, he, ih, List.map_cons, List.sum_cons]; ring
  simpa only [resExpr, Layer.resid, ← List.ofFn_eq_map, List.sum_ofFn, value, state] using aux (List.finRange H)

theorem eval_gate (L : Layer d H) (x : Fin d → Expr σ) (j i) :
    c.eval o (gateExpr L x j) i = L.gate c (state c o x) i j := by
  simp only [gateExpr, Context.eval, Context.eval_linear, eval_res, Layer.gate]

theorem eval_layer (L : Layer d H) (x : Fin d → Expr σ) :
    state c o (layer L x) = L.next c (state c o x) := by
  funext i a
  change c.eval o (layer L x a) i = _
  rw [layer_eq]
  simp only [Context.eval, eval_res, Context.eval_linear, Layer.next]
  congr 1
  apply congrArg (dot _)
  funext u
  unfold hiddenExpr
  split <;> simp only [Context.eval, eval_gate]

theorem all_linear (M : Margins) (v : Vec d) (x : Fin d → Expr σ) :
    (linear v x).All (c.nodeMargin M o) ↔ ∀ i, (x i).All (c.nodeMargin M o) := by
  have aux (js : List (Fin d)) : (js.foldr (fun j acc => Expr.add (.scale (v j) (x j)) acc) (Expr.const 0)).All
      (c.nodeMargin M o) ↔ ∀ j ∈ js, (x j).All (c.nodeMargin M o) := by
    induction js with
    | nil => simp [Expr.All, Context.nodeMargin]
    | cons j js ih => simpa [Expr.All, Context.nodeMargin] using
                        and_congr_right (a:=(x j).All _) (fun _ => ih)
  simpa [linear] using aux (List.finRange d)

theorem all_res (L : Layer d H) (x : Fin d → Expr σ) (M : Margins) (a : Fin d) :
    (resExpr L x a).All (c.nodeMargin M o) ↔
      (x a).All (c.nodeMargin M o) ∧ ∀ h, (headExpr (L.heads h) x a).All (c.nodeMargin M o) := by
  have aux (hs : List (Fin H)) : (hs.foldr (fun h acc => .add (headExpr (L.heads h) x a) acc) (x a)).All
      (c.nodeMargin M o) ↔ (x a).All (c.nodeMargin M o) ∧ ∀ h ∈ hs, (headExpr (L.heads h) x a).All (c.nodeMargin M o) := by
    induction hs with
    | nil => simp
    | cons h hs ih =>
      simp only [List.foldr_cons, Expr.All, Context.nodeMargin, true_and, List.forall_mem_cons, ih]
      tauto
  simpa [resExpr] using aux (List.finRange H)

theorem all_head (a : AttentionHead d) (x : Fin d → Expr σ) (i : Fin d) (M : Margins) :
    (headExpr a x i).All (c.nodeMargin M o) ↔
     (∀ u v, c.index v ≤ c.index u → HeadSpec.AwayFromBoundaries a.spec.precision M.η
        (dot (a.key.mulVec (state c o x v)) (a.query.mulVec (state c o x u)) +
          a.spec.position (c.index u-c.index v))) ∧ ∀ t, (x t).All (c.nodeMargin M o) := by
  simp only [headExpr, Expr.All, Context.nodeMargin, Context.score, Context.eval_linear, all_linear]
  constructor
  · intro h; exact ⟨h.1, h.2.2.2⟩
  · rintro ⟨h,hx⟩; exact ⟨h, fun _ => hx, fun _ => hx, hx⟩

theorem safe_layer (L : Layer d H) (x : Fin d → Expr σ) (M : Margins) (hd : 0 < d) :
    (∀ a, (layer L x a).All (c.nodeMargin M o)) ↔
    (∀ a, (x a).All (c.nodeMargin M o)) ∧ L.Safe c M (state c o x) := by
  let safe := Expr.All (c.nodeMargin M o)
  have decomp (a) : safe (layer L x a) ↔ safe (resExpr L x a) ∧ ∀ j, safe (hiddenExpr L x j) := by
    simp [safe, layer_eq, Expr.All, Context.nodeMargin, all_linear]
  have gates (j) : safe (hiddenExpr L x j) ↔ (∀ a, safe (resExpr L x a)) ∧
      (L.activation j = .step → ∀ i, M.decision c.size ≤ |L.gate c (state c o x) i j|) := by
    cases hj : L.activation j <;> simp [safe, hiddenExpr, gateExpr, hj, Expr.All, Context.nodeMargin,
      all_linear, Context.eval, Context.eval_linear, eval_res, Layer.gate, and_comm]
  let a₀ : Fin d := ⟨0,hd⟩
  constructor
  · intro h
    have hr a := (all_res c o L x M a).mp ((decomp a).mp (h a)).1
    exact ⟨fun a => (hr a).1, fun h => ((all_head c o _ x a₀ M).mp ((hr a₀).2 h)).1,
      fun j => ((gates j).mp (((decomp a₀).mp (h a₀)).2 j)).2⟩
  · rintro ⟨hx,hw,hg⟩
    have hr a := (all_res c o L x M a).mpr ⟨hx a, fun h => (all_head c o _ x a M).mpr ⟨hw h, hx⟩⟩
    exact fun a => (decomp a).mpr ⟨hr a, fun j => (gates j).mpr ⟨hr,hg j⟩⟩

/-- Execute all matrix layers on an arbitrary finite causal context. -/
def execute (ls : List (Layer d H)) (s : P → Vec d) :=
  ls.foldl (fun u L => L.next c u) s

def safeRun (M : Margins) : List (Layer d H) → (P → Vec d) → Prop
  | [], _ => True
  | L :: ls, s => L.Safe c M s ∧ safeRun M ls (L.next c s)

theorem eval_execute (ls : List (Layer d H)) (x : Fin d → Expr σ) :
    state c o (ls.foldl (fun v L => layer L v) x) = execute c ls (state c o x) := by
  induction ls generalizing x with
  | nil => rfl
  | cons L ls ih => simpa only [execute, List.foldl_cons, eval_layer] using ih (layer L x)

theorem safe_execute (M : Margins) (hd : 0 < d) (ls : List (Layer d H)) (x : Fin d → Expr σ) :
    (∀ a, ((ls.foldl (fun v L => layer L v) x) a).All (c.nodeMargin M o)) ↔
    (∀ a, (x a).All (c.nodeMargin M o)) ∧ safeRun c M ls (state c o x) := by
  induction ls generalizing x with
  | nil => simp [safeRun]
  | cons L ls ih =>
    rw [List.foldl_cons, ih, safe_layer _ _ _ _ _ hd, safeRun, eval_layer, and_assoc]

def initial (T : Transformer σ) (i : P) (a : Fin T.width) :=
  T.embed (c.token i) a + T.position (o + c.index i) a

def readScores (T : Transformer σ) (i : P) (s : σ) :=
  dot (T.readout s) (execute c T.layers (initial c o T) i)

theorem eval_scores (T : Transformer σ) (i : P) (s : σ) :
    c.eval o (T.scores s) i = readScores c o T i s := by
  unfold scores
  rw [Context.eval_linear]
  unfold readScores
  let x (a : Fin T.width) := Expr.input (fun t => T.embed t a) (fun j => T.position j a)
  change dot (T.readout s) (state c o (T.layers.foldl (fun v L => layer L v) x) i) = _
  rw [eval_execute]
  rfl

theorem safe_scores (T : Transformer σ) (hd : 0 < T.width) (M : Margins) (s : σ) :
    (T.scores s).All (c.nodeMargin M o) ↔ safeRun c M T.layers (initial c o T) := by
  simp only [scores, all_linear, safe_execute _ _ _ hd, Expr.All, Context.nodeMargin, implies_true, true_and]
  rfl

/-- Matrix-layer form of admissibility, including each visited gate and the
winning-score gap at every position of the public split. -/
theorem validThrough_iff [Fintype σ] [LinearOrder σ] [Nonempty σ] (T : Transformer σ)
    (hd : 0 < T.width) (M : Margins) (w : ℕ) : T.ValidThrough M w ↔
    ∀ l r, 0 < l+r → l+r ≤ w → ∀ (x : Fin l → Option σ) (y : Fin r → Option σ),
    ValidSplit x y → let ctx := Context.split x y
                     safeRun ctx M T.layers (initial ctx 0 T) ∧
                       ∀ i, outputGap (M.decision (l+r)) (readScores ctx 0 T i) := by
  have node {l r} (x : Fin l → Option σ) (y : Fin r → Option σ) (s : σ) :
      (T.scores s).All (Expr.marginAt M x y) ↔
      safeRun (Context.split x y) M T.layers (initial (Context.split x y) 0 T) :=
    ((T.scores s).all_congr (fun e => (Context.margin_split x y M e).symm)).trans
      (safe_scores _ _ _ hd _ s)
  have read {l r} (x : Fin l → Option σ) (y : Fin r → Option σ) (i) (s : σ) :=
    (eval_scores (Context.split x y) 0 T i s).symm.trans (congrFun (Context.eval_split x y 0 (T.scores s)) i)
  have left {l r} (x : Fin l → Option σ) (y : Fin r → Option σ) (i : Fin l) :
      readScores (Context.split x y) 0 T (.inl i) = fun s => (T.scores s).left (l+r) 0 x i :=
    funext (fun s => read x y (.inl i) s)
  have right {l r} (x : Fin l → Option σ) (y : Fin r → Option σ) (i : Fin r) :
      readScores (Context.split x y) 0 T (.inr i) = fun s => (T.scores s).right 0 x y i :=
    funext (fun s => read x y (.inr i) s)
  constructor
  · intro h l r pos hw x y hv
    obtain ⟨hn,hl,hr⟩ := h l r pos hw x y hv
    refine ⟨(node x y (Classical.arbitrary σ)).mp (hn _), ?_⟩
    rintro (i|i)
    · simpa only [left] using hl i
    · simpa only [right] using hr i
  · intro h l r pos hw x y hv
    obtain ⟨hn,hs⟩ := h l r pos hw x y hv
    exact ⟨fun s => (node x y s).mpr hn,
      fun i => by simpa only [left] using hs (.inl i),
      fun i => by simpa only [right] using hs (.inr i)⟩

theorem eval_eq_of_valid_scores [Fintype σ] [LinearOrder σ] [Nonempty σ] (T U : Transformer σ)
    (x : Word σ) (o z : ℕ)
    (agree : ∀ l r, l+r = length x → ∀ (a : Fin l → Option σ) (b : Fin r → Option σ), ValidSplit a b → ∀ i s,
      readScores (Context.split a b) o T i s = readScores (Context.split a b) z U i s) :
    T.eval o x = U.eval z x := by
  let m := length x
  let l := m/2
  let r := m-l
  have size : l+r = m := by dsimp [l,r]; omega
  let a := fun j : Fin l => tokenAt x j.val
  let b := fun j : Fin r => tokenAt x (l+j.val)
  let ctx := Context.split a b
  have tok (i : ℕ) (hi : i < m) : tokenAt x i = none ↔ i = 0 := by
    by_cases zero : i = 0
    · simp [tokenAt,zero]
    · have hlt : i-1 < x.length := by dsimp [m,length] at hi; omega
      simp [tokenAt,zero,List.getElem?_eq_getElem hlt]
  have ok : ValidSplit a b := ⟨fun i => tok _ (by have := i.isLt; omega),
    fun i => tok _ (by have := i.isLt; omega)⟩
  have eq (s : σ) (i) : ctx.eval o (T.scores s) i = ctx.eval z (U.scores s) i := by
    rw [eval_scores, eval_scores]
    exact agree l r size a b ok i s
  funext i
  apply congrArg winner
  funext s
  change (if hi : i.val < l then _ else _) = (if hi : i.val < l then _ else _)
  split
  · rename_i hi
    have h := eq s (Sum.inl ⟨i.val,hi⟩)
    simpa only [ctx, Context.eval_split, Sum.elim_inl, size] using h
  · rename_i hi
    have hi' : i.val-l < r := by have hi'' : i.val < m := i.isLt; omega
    have h := eq s (Sum.inr ⟨i.val-l,hi'⟩)
    simpa only [ctx, Context.eval_split, Sum.elim_inr] using h

theorem eval_eq_of_readScores [Fintype σ] [LinearOrder σ] [Nonempty σ] (T U : Transformer σ)
    (x : Word σ) (o z : ℕ)
    (agree : ∀ l r, l+r = length x → ∀ (a : Fin l → Option σ) (b : Fin r → Option σ) i s,
      readScores (Context.split a b) o T i s = readScores (Context.split a b) z U i s) :
    T.eval o x = U.eval z x :=
  eval_eq_of_valid_scores T U x o z (fun l r size a b _ => agree l r size a b)

end Transformer
end
end Huang
