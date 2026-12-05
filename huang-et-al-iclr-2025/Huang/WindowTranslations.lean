import Huang.Locality
import Huang.Witness
import Huang.ProductPeriod

namespace Huang
open WindowFamily
noncomputable section

variable {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ]

/-- From a fixed Limit Transformer to a bounded sequence of ordinary
offset-independent implementations on physical windows of width w. -/
def LimitToWindow (σ : Type) [Fintype σ] [LinearOrder σ] [Nonempty σ] (policy : PrecisionRule)
    (M : Margins) : Prop :=
  ∀ T : Transformer σ, LimitParameters policy T → (∀ k, T.ValidThrough M k) →
    ∃ C : ℝ, ∀ w : ℕ, ∃ t : FiniteTransformer σ policy M w,
      t.model.regularizer w t.paramBits t.attBits ≤ C ∧
      (windows σ policy M).Fits t (T.eval 0) w

/-- The reverse translation on the shortened test window. The common raw lag
cutoff, bounded residue tables, and regularizer bound are inputs. Its output is a finite dyadic table,
preserving all outputs on the test window and the margins through that window. -/
def WindowToLimit (σ : Type) [Fintype σ] [LinearOrder σ] [Nonempty σ] (policy : PrecisionRule)
    (M : Margins) : Prop :=
  ∀ (C : ℝ) (R D : ℕ), 0 < D → ∃ b start : ℕ, ∀ n : Stage, start < n.val →
    ∀ t : FiniteTransformer σ policy M (3*n.val), t.model.regularizer (3*n.val) t.paramBits t.attBits ≤ C →
    (∀ h j, R ≤ j → j < 3*n.val → t.model.raw h j = 0) →
    t.model.ProductsPeriodicThrough D (2*n.val) (3*n.val) →
    ∃ q : Tables σ b, policy.allows q.paramBits q.attBits ∧ q.decode.ValidThrough M (2*n.val) ∧
      (windows σ policy M).Fits t (q.decode.eval 0) (2*n.val)

def Guaranteed (policy : PrecisionRule) (M : Margins) (f : Task σ) :=
  let W := windows σ policy M
  Nonempty (W.Run f) ∧ ∀ r : W.Run f, W.Bounded r ∧ W.Generalizes r

def Realizable (policy : PrecisionRule) (M : Margins) (f : Task σ) :=
  ∃ T : Transformer σ, LimitParameters policy T ∧ (∀ k, T.ValidThrough M k) ∧ T.eval 0 = f

/-- Theorem 7 with common learning margins, conditional on the two architecture
translations. Neither translation is introduced as a Lean axiom. -/
theorem theorem7_of_window_translations (policy : PrecisionRule) (M : Margins)
    (forward : LimitToWindow σ policy M) (backward : WindowToLimit σ policy M) (f : Task σ) :
    Realizable policy M f ↔ Guaranteed policy M f := by
  classical
  let W := windows σ policy M
  let D := descriptions σ policy M
  have expressed : Realizable policy M f ↔ Expresses D f := by
    constructor
    · rintro ⟨T, hp, hm, eq⟩
      exact ⟨T, eq, fun k => ⟨hp, hm k⟩⟩
    · rintro ⟨T, eq, hm⟩
      exact ⟨T, (hm 0).1, fun k => (hm k).2, eq⟩
  apply expressed.trans
  apply W.theorem7_of_translations D
  · intro hf
    obtain ⟨T, hp, hm, rfl⟩ := expressed.mpr hf
    obtain ⟨C, hC⟩ := forward T hp hm
    refine ⟨C, fun n => ?_⟩
    obtain ⟨t, hc, ht⟩ := hC (3*n.val)
    exact ⟨t, fun x hx => ht x (by omega), hc⟩
  · intro run bound
    obtain ⟨R, hR⟩ := uniform_locality run bound
    obtain ⟨C, hC⟩ := bound
    obtain ⟨period, positive, residues⟩ := Transformer.uniform_product_period (σ:=σ) ⌈C⌉₊
    obtain ⟨b, start, table⟩ := backward C R period positive
    refine ⟨Finset.univ.image (Tables.decode (σ:=σ) (b:=b)), start, fun n hn => ?_⟩
    obtain ⟨q, hp, hm, fit⟩ := table n hn (run.model n) (hC n) (hR n)
      (residues n (run.model n) ((hC n).trans (Nat.le_ceil C)))
    exact ⟨q.decode, Finset.mem_image_of_mem _ (Finset.mem_univ q), fit, q.parameters policy hp, hm⟩

/-- Literal reading of condition (1) with a witness's own margins and shared
precision. The manuscript flags the change of quantifiers in this statement. -/
def PaperTheorem7 (σ : Type) [Fintype σ] [LinearOrder σ] [Nonempty σ] : Prop :=
  ∀ (M : Margins) (f : Task σ), Causal f →
    ((∃ witnessMargins, Realizable .shared witnessMargins f) ↔ Guaranteed .shared M f)

/-- The extra implication required if realizability in condition (1) is read
with existential margin constants. -/
theorem paperTheorem7_of_translations
    (align : ∀ (M : Margins) (f : Task σ), Causal f →
      (∃ W, Realizable .shared W f) → Realizable .shared M f)
    (forward : ∀ M, LimitToWindow σ .shared M)
    (backward : ∀ M, WindowToLimit σ .shared M) : PaperTheorem7 σ := by
  intro M f causal
  have common := theorem7_of_window_translations .shared M (forward M) (backward M) f
  exact ⟨fun h => common.mp (align M f causal h), fun h => ⟨M, common.mpr h⟩⟩

/-- The arithmetic example in the manuscript's precision-gap note. -/
theorem translation_precision_example :
    ¬ OnGrid 1 ((1/2 : ℝ)^4) ∧ Communication.gridValue 1 ((1/2 : ℝ)^4) = 0 ∧
    Communication.gridValue 4 ((1/2 : ℝ)^4) = 1/16 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    have hz' : (z : ℝ) = 1/8 := by linarith
    have h₁ : 0 < z := by exact_mod_cast (show (0:ℝ) < z by rw [hz']; norm_num)
    have h₂ : z < 1 := by exact_mod_cast (show (z:ℝ) < 1 by rw [hz']; norm_num)
    omega
  · norm_num [Communication.gridValue, Communication.gridIndex]
  · norm_num [Communication.gridValue, Communication.gridIndex]

end
end Huang
