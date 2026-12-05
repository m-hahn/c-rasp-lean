import Huang.HypothesisClass
import Mathlib.Tactic.DeriveFintype

namespace Huang
open Communication WindowFamily
noncomputable section

/-- An infinite model has one parameter precision for every window, including
the relative-position table, and a single attention precision across heads. -/
def LimitParameters {σ : Type} (policy : PrecisionRule) (T : Transformer σ) : Prop :=
  T.Periodic ∧ ∃ p pa : ℕ, policy.allows p pa ∧ (∀ w, T.ParametersOnGrid w p) ∧
    ∀ h : T.HeadIndex, (T.atHead h).spec.precision = pa ∧ ∀ j, OnGrid p ((T.atHead h).spec.position j)

def descriptions (σ : Type) [Fintype σ] [LinearOrder σ] [Nonempty σ] (policy : PrecisionRule) (M : Margins) :
    Descriptions σ where
  Code := Transformer σ
  eval T := T.eval 0
  validThrough T k := LimitParameters policy T ∧ T.ValidThrough M k
  restrict le h := ⟨h.1, fun l r pos inside => h.2 l r pos (inside.trans le)⟩

abbrev Index (b : ℕ) := Fin (b+1)

/-- The finite descriptions in the translation lemma. The array bound controls
all dimensions, integer numerators, precisions, period and locality radius.
Unused array entries are ignored by the decoder. -/
structure HeadTable (b : ℕ) where
  radius : Index b
  key : Index b → Index b → Index (2*b)
  query : Index b → Index b → Index (2*b)
  value : Index b → Index b → Index (2*b)
  lag : Index b → Index (2*b)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
instance {b} : Fintype (HeadTable b) := by classical exact derive_fintype% _

structure LayerTable (b : ℕ) where
  heads : Index b → HeadTable b
  hidden : Index b
  A : Index b → Index b → Index (2*b)
  B : Index b → Index b → Index (2*b)
  bias : Index b → Index (2*b)
  step : Index b → Bool

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
instance {b} : Fintype (LayerTable b) := by classical exact derive_fintype% _

structure Shape (b : ℕ) where
  width : Index b
  depth : Index b
  heads : Index b
  paramBits : Index b
  attBits : Index b
  /-- The actual period is one larger. -/
  periodPred : Index b

instance {b} : Fintype (Shape b) := by classical exact derive_fintype% _

structure Tables (σ : Type) (b : ℕ) extends Shape b where
  embed : Option σ → Index b → Index (2*b)
  pos : Index b → Index b → Index (2*b)
  readout : σ → Index b → Index (2*b)
  layers : Index b → LayerTable b

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
instance {σ b} [Fintype σ] : Fintype (Tables σ b) := by classical exact derive_fintype% _

namespace Tables
variable {σ : Type} {b : ℕ}

def widen {k : Index b} (i : Fin k.val) : Index b := ⟨i.val, i.isLt.trans k.isLt⟩

def scalar (t : Tables σ b) (z : Index (2*b)) := ((z.val : ℝ)-b) / 2^t.paramBits.val

theorem scalar_grid (t : Tables σ b) (z) : OnGrid t.paramBits.val (t.scalar z) :=
  ⟨(z.val : ℤ)-b, by simp [scalar]⟩

def matrix (t : Tables σ b) {u v : Index b} (m : Index b → Index b → Index (2*b)) :
    Mat u.val v.val := fun i j => t.scalar (m (widen i) (widen j))

def decodeLayer (t : Tables σ b) (l : Index b) : Layer t.width.val t.heads.val where
  heads h :=
    let a := (t.layers l).heads (widen h)
    { key := t.matrix a.key
      query := t.matrix a.query
      value := t.matrix a.value
      spec := { precision := t.attBits.val
                radius := a.radius.val
                position := fun j => if hj : j < a.radius.val then t.scalar (a.lag ⟨j,hj.trans a.radius.isLt⟩) else 0
                local' := fun j hj => dif_neg (by omega) } }
  hidden := (t.layers l).hidden.val
  A := t.matrix (t.layers l).A
  B := t.matrix (t.layers l).B
  bias i := t.scalar ((t.layers l).bias (widen i))
  activation i := if (t.layers l).step (widen i) then .step else .relu

def decode (t : Tables σ b) : Transformer σ where
  width := t.width.val
  heads := t.heads.val
  embed a i := t.scalar (t.embed a (widen i))
  position j i := t.scalar (t.pos ⟨j%(t.periodPred.val+1),
    (Nat.mod_lt _ (Nat.succ_pos _)).trans_le (by have := t.periodPred.isLt; omega)⟩ (widen i))
  layers := List.ofFn fun l : Fin t.depth.val => t.decodeLayer (widen l)
  readout s i := t.scalar (t.readout s (widen i))

theorem parameters (t : Tables σ b) (policy : PrecisionRule) (hp : policy.allows t.paramBits t.attBits) :
    LimitParameters policy t.decode := by
  refine ⟨⟨⟨t.periodPred.val+1, by omega⟩, fun j => ?_⟩, t.paramBits, t.attBits, hp, ?_, ?_⟩
  · funext i
    simp [decode, Nat.add_mod_right]
  · intro w
    refine ⟨fun _ _ => t.scalar_grid _, fun _ _ _ => t.scalar_grid _, fun _ _ => t.scalar_grid _, ?_, ?_⟩
    · intro h i j
      dsimp [Transformer.atHead, decode, List.get_eq_getElem]
      simp only [List.getElem_ofFn]
      exact ⟨t.scalar_grid _, t.scalar_grid _, t.scalar_grid _⟩
    · intro l
      have layerEq : t.decode.layers.get l = t.decodeLayer (widen (⟨l.val, by simpa [decode] using l.isLt⟩ : Fin t.depth.val)) := by
        simp [decode, List.get_eq_getElem]
      rw [layerEq]
      exact ⟨fun _ _ => t.scalar_grid _, fun _ _ => t.scalar_grid _, fun _ => t.scalar_grid _⟩
  · intro h
    simp only [Transformer.atHead, decode, List.get_eq_getElem, List.getElem_ofFn, decodeLayer]
    refine ⟨trivial, fun j => ?_⟩
    split <;> first | exact t.scalar_grid _ | exact OnGrid.zero _

end Tables
end
end Huang
