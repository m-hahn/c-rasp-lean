import Huang.Margins
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Rank

namespace Huang
open Communication
open scoped NNReal
noncomputable section

def OnGrid (p : ℕ) (x : ℝ) := ∃ z : ℤ, x = z / (2:ℝ)^p

namespace OnGrid

theorem zero (p : ℕ) : OnGrid p 0 := ⟨0, by simp⟩

theorem add {p x y} (hx : OnGrid p x) (hy : OnGrid p y) : OnGrid p (x+y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a+b, by push_cast; ring⟩

theorem sum {ι : Type} {p} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, OnGrid p (f i)) :
    OnGrid p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero p
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i (by simp)).add
                             (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem mul {p q x y} (hx : OnGrid p x) (hy : OnGrid q y) : OnGrid (p+q) (x*y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a*b, by push_cast; rw [pow_add]; ring⟩

theorem separated {p x} (hx : OnGrid p x) (hn : x ≠ 0) : (2^p : ℝ)⁻¹ ≤ |x| := by
  obtain ⟨z, rfl⟩ := hx
  have hz : z ≠ 0 := fun h => hn (by simp [h])
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^p), ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hz) (by positivity)

end OnGrid

namespace Transformer
variable {σ : Type}

abbrev LayerIndex (T : Transformer σ) := Fin T.layers.length
abbrev HeadIndex (T : Transformer σ) := T.LayerIndex × Fin T.heads
def atHead (T : Transformer σ) (h : T.HeadIndex) := (T.layers.get h.1).heads h.2

def raw (T : Transformer σ) (h : T.HeadIndex) (j : ℕ) :=
  dot ((T.atHead h).key.mulVec (T.position 0)) ((T.atHead h).query.mulVec (T.position j))

def energy (T : Transformer σ) (j : ℕ) := ∑ h, (T.raw h j)^2

/-- All entries of the active parameter arrays have a single dyadic precision. -/
def ParametersOnGrid (T : Transformer σ) (w p : ℕ) :=
  (∀ a i, OnGrid p (T.embed a i)) ∧
  (∀ j < w, ∀ i, OnGrid p (T.position j i)) ∧
  (∀ s i, OnGrid p (T.readout s i)) ∧
  (∀ h : T.HeadIndex, ∀ i j, OnGrid p ((T.atHead h).key i j) ∧
    OnGrid p ((T.atHead h).query i j) ∧ OnGrid p ((T.atHead h).value i j)) ∧
  ∀ l : T.LayerIndex,
    (∀ i j, OnGrid p ((T.layers.get l).A i j)) ∧ (∀ i j, OnGrid p ((T.layers.get l).B i j)) ∧
    (∀ i, OnGrid p ((T.layers.get l).bias i))

theorem raw_grid (T : Transformer σ) {w p j : ℕ} (hj : j < w) (h : T.ParametersOnGrid w p)
    (a : T.HeadIndex) : OnGrid (4*p) (T.raw a j) := by
  rw [show 4*p = (p+p)+(p+p) by omega]
  unfold raw dot Matrix.mulVec dotProduct
  apply OnGrid.sum
  intro i _
  apply OnGrid.mul
  · exact OnGrid.sum _ _ (fun t _ => ((h.2.2.2.1 a i t).1).mul (h.2.1 0 (by omega) t))
  · exact OnGrid.sum _ _ (fun t _ => ((h.2.2.2.1 a i t).2.1).mul (h.2.1 j hj t))

/-- Ordered value paths. Each layer is skipped or contributes one value matrix. -/
def valuePaths {d H : ℕ} : List (Layer d H) → Set (Mat d d)
  | [] => {1}
  | l :: ls => valuePaths ls ∪ {s | ∃ t ∈ valuePaths ls, ∃ h, s = t * (l.heads h).value}

def source (T : Transformer σ) (v : Vec T.width) :=
  (∃ a, v = T.embed a) ∨ ∃ l : T.LayerIndex, ∃ j, ∀ i, v i = (T.layers.get l).B i j

def readRow (T : Transformer σ) (v : Vec T.width) :=
  (∃ a, v = T.readout a) ∨ ∃ l : T.LayerIndex, ∃ j, v = (T.layers.get l).A j

def alpha (T : Transformer σ) (h : T.HeadIndex) (s t : Mat T.width T.width) (u v : Vec T.width) :=
  dot ((T.atHead h).key.mulVec (s.mulVec u)) ((T.atHead h).query.mulVec (t.mulVec v))

/-- Full-square invariance for two positional sources and constancy for a
single positional source, in both argument orders and for linear read rows. -/
def Invariant (T : Transformer σ) (w : ℕ) :=
  (∀ h, ∀ s ∈ valuePaths T.layers, ∀ t ∈ valuePaths T.layers,
    (∀ i j o, i+o < w → j+o < w →
      T.alpha h s t (T.position i) (T.position j) = T.alpha h s t (T.position (i+o)) (T.position (j+o))) ∧
    (∀ v, T.source v → ∀ i j, i < w → j < w →
      T.alpha h s t v (T.position i) = T.alpha h s t v (T.position j) ∧
      T.alpha h s t (T.position i) v = T.alpha h s t (T.position j) v)) ∧
  ∀ s ∈ valuePaths T.layers, ∀ u, T.readRow u → ∀ i j, i < w → j < w →
    dot u (s.mulVec (T.position i)) = dot u (s.mulVec (T.position j))

/-- Definition 4, with Euclidean operator, Frobenius, and vector norms. -/
def spectral {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (m : Matrix ι κ ℝ) : ℝ≥0 :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin m)‖₊

def euclidean {d : ℕ} (v : Vec d) : ℝ≥0 := ‖(WithLp.equiv 2 _).symm v‖₊

def frobenius {a b : ℕ} (m : Mat a b) : ℝ≥0 := ⟨Real.sqrt (∑ i, ∑ j, (m i j)^2), Real.sqrt_nonneg _⟩

def fixedCharges [Fintype σ] (T : Transformer σ) (pa : ℕ) : List ℝ≥0 := [
  T.layers.length, T.heads, pa,
  Finset.univ.sup (fun h : T.HeadIndex => ((T.atHead h).value.rank : ℝ≥0)),
  Finset.univ.sup (fun h : T.HeadIndex => spectral ((T.atHead h).key.transpose * (T.atHead h).query)),
  Finset.univ.sup (fun h : T.HeadIndex => spectral (T.atHead h).value),
  Finset.univ.sup (fun l : T.LayerIndex => frobenius (T.layers.get l).A),
  Finset.univ.sup (fun l : T.LayerIndex => frobenius (T.layers.get l).B),
  spectral T.readout, Finset.univ.sup (fun a => euclidean (T.embed a)),
  Finset.univ.sup (fun l : T.LayerIndex => euclidean (T.layers.get l).bias)]

def fixedCost [Fintype σ] (T : Transformer σ) (pa : ℕ) := (T.fixedCharges pa).sum

def posCost (T : Transformer σ) (w : ℕ) := (Finset.range w).sup (fun j => euclidean (T.position j))

def regularizer [Fintype σ] (T : Transformer σ) (w p pa : ℕ) : ℝ :=
  (p : ℝ) + T.fixedCost pa + T.posCost w + ∑ j ∈ Finset.range w, T.energy j

theorem precision_le_cost [Fintype σ] (T : Transformer σ) (w p pa : ℕ) : (p : ℝ) ≤ T.regularizer w p pa := by
  unfold regularizer energy
  exact le_add_of_nonneg_right (by positivity) |>.trans
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

end Transformer

/-- Theorem 7 uses independent parameter and attention precisions. The shared
rule describes the special case in which the two bit counts coincide. -/
inductive PrecisionRule where | shared | separate

def PrecisionRule.allows (policy : PrecisionRule) (parameters attention : ℕ) :=
  match policy with | .shared => parameters = attention | .separate => True

structure FiniteTransformer (σ : Type) [Fintype σ] [LinearOrder σ] [Nonempty σ]
    (policy : PrecisionRule) (M : Margins) (w : ℕ) where
  model : Transformer σ
  paramBits : ℕ
  attBits : ℕ
  precision : policy.allows paramBits attBits
  grid : model.ParametersOnGrid w paramBits
  logits : ∀ h : model.HeadIndex, (model.atHead h).spec.precision = attBits
  ordinary : ∀ h : model.HeadIndex, ∀ j, (model.atHead h).spec.position j = 0
  invariant : model.Invariant w
  margins : model.ValidThrough M w

namespace FiniteTransformer
variable {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ] {policy M}

def crop {w r} (t : FiniteTransformer σ policy M w) (le : r ≤ w) : FiniteTransformer σ policy M r where
  model := t.model
  paramBits := t.paramBits
  attBits := t.attBits
  precision := t.precision
  logits := t.logits
  ordinary := t.ordinary
  grid := ⟨t.grid.1, fun j hj => t.grid.2.1 j (hj.trans_le le), t.grid.2.2⟩
  margins := fun l k pos inside => t.margins l k pos (inside.trans le)
  invariant := ⟨fun h s hs u hu =>
    ⟨fun i j o hi hj => (t.invariant.1 h s hs u hu).1 i j o (hi.trans_le le) (hj.trans_le le),
     fun v hv i j hi hj => (t.invariant.1 h s hs u hu).2 v hv i j (hi.trans_le le) (hj.trans_le le)⟩,
    fun s hs u hu i j hi hj => t.invariant.2 s hs u hu i j (hi.trans_le le) (hj.trans_le le)⟩

end FiniteTransformer

def windows (σ : Type) [Fintype σ] [LinearOrder σ] [Nonempty σ] (policy : PrecisionRule) (M : Margins) :
    WindowFamily σ where
  Model := FiniteTransformer σ policy M
  eval t := t.model.eval
  cost {w} t := t.model.regularizer w t.paramBits t.attBits
  nonneg t := (Nat.cast_nonneg _).trans (t.model.precision_le_cost ..)

end
end Huang
