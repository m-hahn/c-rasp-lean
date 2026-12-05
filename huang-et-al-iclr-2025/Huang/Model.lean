import Huang.Scores
import Huang.Inference

/-! Scalar expressions for the entries of the residual stream. Matrix layers
below compile to these expressions. A sequence is evaluated on two adjacent
chunks. The left evaluator knows the total length, even when the suffix is
unknown. Right attention normalizes over the union of both chunks. -/

namespace Huang
open Communication
open scoped NNReal
noncomputable section

inductive Expr (σ : Type) where
  | input (token : Option σ → ℝ) (position : ℕ → ℝ)
  | const (c : ℝ)
  | add (x y : Expr σ)
  | scale (c : ℝ) (x : Expr σ)
  | relu (x : Expr σ)
  | step (x : Expr σ)
  | att {d : ℕ} (h : HeadSpec) (key query : Fin d → Expr σ) (value : Expr σ)

namespace Expr
variable {σ : Type}

def left {l : ℕ} (m o : ℕ) (x : Fin l → Option σ) : Expr σ → Fin l → ℝ
  | .input tok pos, i => tok (x i) + pos (o+i.val)
  | .const c, _ => c
  | .add s t, i => left m o x s i + left m o x t i
  | .scale c s, i => c * left m o x s i
  | .relu s, i => max 0 (left m o x s i)
  | .step s, i => if 0 < left m o x s i then 1 else 0
  | .att h K Q v, i => average (fun j => if j ≤ i then expWeight h.precision m
      (dot (fun t => left m o x (K t) j) (fun t => left m o x (Q t) i) + h.position (i.val-j.val))
      else 0) (left m o x v)

def right {l r : ℕ} (o : ℕ) (x : Fin l → Option σ) (y : Fin r → Option σ) :
    Expr σ → Fin r → ℝ
  | .input tok pos, i => tok (y i) + pos (o+(l+i.val))
  | .const c, _ => c
  | .add s t, i => right o x y s i + right o x y t i
  | .scale c s, i => c * right o x y s i
  | .relu s, i => max 0 (right o x y s i)
  | .step s, i => if 0 < right o x y s i then 1 else 0
  | .att h K Q v, i =>
    let q := fun t => right o x y (Q t) i
    average (Sum.elim
      (fun j => expWeight h.precision (l+r)
        (dot (fun t => left (l+r) o x (K t) j) q + h.position (l+i.val-j.val)))
      (fun j => if j ≤ i then expWeight h.precision (l+r)
        (dot (fun t => right o x y (K t) j) q + h.position (i.val-j.val)) else 0))
      (Sum.elim (left (l+r) o x v) (right o x y v))

end Expr

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) ℝ

structure AttentionHead (d : ℕ) where
  key : Mat d d
  query : Mat d d
  value : Mat d d
  spec : HeadSpec

inductive Activation where | relu | step

structure Layer (d H : ℕ) where
  heads : Fin H → AttentionHead d
  hidden : ℕ
  A : Mat hidden d
  bias : Vec hidden
  B : Mat d hidden
  activation : Fin hidden → Activation

/-- Zero-based physical positions. Periodicity and the learning margins are
imposed separately. On ordinary transformers the relative position term is zero. -/
structure Transformer (σ : Type) where
  width : ℕ
  heads : ℕ
  embed : Option σ → Vec width
  position : ℕ → Vec width
  layers : List (Layer width heads)
  readout : σ → Vec width

namespace Transformer
variable {σ : Type}

def linear {d : ℕ} (row : Vec d) (x : Fin d → Expr σ) : Expr σ :=
  (List.finRange d).foldr (fun j acc => .add (.scale (row j) (x j)) acc) (.const 0)

def layer {d H : ℕ} (L : Layer d H) (x : Fin d → Expr σ) : Fin d → Expr σ :=
  let residual := fun i => (List.finRange H).foldr (fun h acc =>
    let a := L.heads h
    .add (.att a.spec (fun j => linear (a.key j) x) (fun j => linear (a.query j) x)
                 (linear (a.value i) x)) acc) (x i)
  let hidden := fun i =>
    let z := Expr.add (.const (L.bias i)) (linear (L.A i) residual)
    match L.activation i with | .relu => Expr.relu z | .step => Expr.step z
  fun i => .add (residual i) (linear (L.B i) hidden)

def scores (T : Transformer σ) (s : σ) : Expr σ :=
  linear (T.readout s) (T.layers.foldl (fun x L => layer L x)
    (fun i => .input (fun t => T.embed t i) (fun j => T.position j i)))

def Periodic (T : Transformer σ) := ∃ p : ℕ+, ∀ i, T.position (i+p.val) = T.position i

end Transformer

/-- Least index achieving the maximum in the fixed output order. -/
def winner {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ] (s : σ → ℝ) : σ :=
  let m := (Finset.univ.image s).max' (Finset.univ_nonempty.image s)
  let candidates := Finset.univ.filter (fun t => s t = m)
  candidates.min' (by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (Finset.max'_mem _ (Finset.univ_nonempty.image s))
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩)

theorem winner_max {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ] (s : σ → ℝ) (j : σ) :
    s j ≤ s (winner s) := by
  unfold winner
  dsimp only
  let m := (Finset.univ.image s).max' (Finset.univ_nonempty.image s)
  have heq : s (winner s) = m := (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter (fun t => s t = m)) _)).2
  change s j ≤ s (winner s)
  rw [heq]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem s (Finset.mem_univ j))

/-- The first token is SOS. All other prefix positions are ordinary symbols. -/
def prefixToken {σ : Type} {N : ℕ} (a : Fin (N-1) → σ) (j : Fin N) : Option σ :=
  if h : j.val = 0 then none else some (a ⟨j.val-1, by have := j.isLt; omega⟩)

def predictRight {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ] (T : Transformer σ) (N : ℕ)
    (a : Fin (N-1) → σ) (b : Fin N → σ) (i : Fin N) :=
  winner (fun s => (T.scores s).right 0 (prefixToken (N:=N) a) (some ∘ b) i)

def tokenAt {σ : Type} (x : Word σ) (j : ℕ) : Option σ :=
  if j = 0 then none else x[j-1]?

/-- Evaluate at a physical offset on arbitrary SOS-prefixed words. The public
cut only indexes the two finite sums making up a causal row. -/
def Transformer.eval {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ] (T : Transformer σ)
    (o : ℕ) (x : Word σ) (i : Fin (length x)) : σ :=
  let m := length x
  let l := m/2
  let a := fun j : Fin l => tokenAt x j.val
  let b := fun j : Fin (m-l) => tokenAt x (l+j.val)
  winner fun s => if hi : i.val < l then (T.scores s).left m o a ⟨i.val, hi⟩
    else (T.scores s).right o a b ⟨i.val-l, by have := i.isLt; dsimp [l,m] at *; omega⟩

end
end Huang
