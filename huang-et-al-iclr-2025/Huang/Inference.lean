import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! The inference and compactness argument of Appendix B.1. Stages are positive
integers. A word stores the symbols *after* SOS, so its physical length is one
more than its list length. Outputs include a prediction at SOS. -/

namespace Huang

abbrev Stage := ℕ+
abbrev Word (σ : Type) := List σ

def length {σ} (x : Word σ) := x.length + 1
abbrev Output {σ : Type} (x : Word σ) := Fin (length x) → σ
abbrev Task (σ : Type) := (x : Word σ) → Output x

/-- Predictions may depend on the public length and the prefix through the query. -/
def Causal {σ} (f : Task σ) : Prop :=
  ∀ (x y : Word σ) (i : Fin (length x)) (j : Fin (length y)),
    length x = length y → i.val = j.val → x.take i.val = y.take j.val → f x i = f y j

/-- A family of admissible finite models, indexed by physical context width. -/
structure WindowFamily (σ : Type) where
  Model : ℕ → Type
  eval : {w : ℕ} → Model w → ℕ → Task σ
  cost : {w : ℕ} → Model w → ℝ
  nonneg : ∀ {w} (t : Model w), 0 ≤ cost t

namespace WindowFamily

variable {σ : Type} (W : WindowFamily σ)

def Fits {w} (t : W.Model w) (f : Task σ) (k : ℕ) :=
  ∀ x : Word σ, length x ≤ k → ∀ o, o + length x ≤ w → W.eval t o x = f x

def Training (f : Task σ) (n : Stage) := {t : W.Model (3 * n.val) | W.Fits t f n}

noncomputable def optimum (f : Task σ) (n : Stage) : ℝ := sInf (W.cost '' W.Training f n)

theorem optimum_le {f : Task σ} {n : Stage} {t} (ht : t ∈ W.Training f n) :
    W.optimum f n ≤ W.cost t :=
  csInf_le ⟨0, by rintro _ ⟨s, _, rfl⟩; exact W.nonneg s⟩ ⟨t, ht, rfl⟩

structure Run (f : Task σ) where
  model (n : Stage) : W.Model (3 * n.val)
  trained (n) : model n ∈ W.Training f n
  nearMin (n) : W.cost (model n) ≤ W.optimum f n + 1 / (n.val : ℝ)

def Bounded {f} (r : W.Run f) := ∃ C : ℝ, ∀ n, W.cost (r.model n) ≤ C

def Generalizes {f} (r : W.Run f) :=
  ∃ n₀ : ℕ, ∀ n : Stage, n₀ < n.val → W.Fits (r.model n) f (2 * n.val)

theorem exists_run {f} (h : ∀ n, (W.Training f n).Nonempty) : Nonempty (W.Run f) := by
  classical
  have pick (n : Stage) : ∃ t ∈ W.Training f n, W.cost t ≤ W.optimum f n + 1 / (n.val : ℝ) := by
    have hn : (0 : ℝ) < n.val := by exact_mod_cast n.property
    obtain ⟨_, ⟨t, ht, rfl⟩, hcost⟩ := exists_lt_of_csInf_lt ((h n).image W.cost)
      (show W.optimum f n < W.optimum f n + 1 / (n.val : ℝ) by exact lt_add_of_pos_right _ (one_div_pos.mpr hn))
    exact ⟨t, ht, hcost.le⟩
  choose t ht hc using pick
  exact ⟨⟨t, ht, hc⟩⟩

/-- Finite candidate descriptions can carry margins verified only through a
window. A candidate that recurs arbitrarily late inherits them at every length. -/
structure Descriptions (σ : Type) where
  Code : Type
  eval : Code → Task σ
  validThrough : Code → ℕ → Prop
  restrict : ∀ {q a b}, a ≤ b → validThrough q b → validThrough q a

variable (D : Descriptions σ)

def Expresses (f : Task σ) := ∃ q, D.eval q = f ∧ ∀ k, D.validThrough q k

def FiniteDescriptions {f} (r : W.Run f) :=
  ∃ (qs : Finset D.Code) (start : ℕ), ∀ n : Stage, start < n.val →
    ∃ q ∈ qs, W.Fits (r.model n) (D.eval q) (2 * n.val) ∧ D.validThrough q (2 * n.val)

/-- A finite family of incorrect or inadmissible descriptions has a single
length at which every such description has already been excluded. -/
private theorem identification_cutoff (qs : Finset D.Code) (f : Task σ) :
    ∃ K : ℕ, ∀ q ∈ qs, (∀ x, length x ≤ K → D.eval q x = f x) →
      D.validThrough q K → D.eval q = f ∧ ∀ k, D.validThrough q k := by
  classical
  induction qs using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert q qs _ ih =>
    obtain ⟨a, ha⟩ := ih
    have one : ∃ b : ℕ, (∀ x, length x ≤ b → D.eval q x = f x) →
        D.validThrough q b → D.eval q = f ∧ ∀ k, D.validThrough q k := by
      by_cases good : D.eval q = f ∧ ∀ k, D.validThrough q k
      · exact ⟨0, fun _ _ => good⟩
      by_cases correct : D.eval q = f
      · obtain ⟨k, hk⟩ : ∃ k, ¬ D.validThrough q k := by
          by_contra! h
          exact good ⟨correct, h⟩
        exact ⟨k, fun _ hv => (hk hv).elim⟩
      · obtain ⟨x, hx⟩ : ∃ x, D.eval q x ≠ f x := by
          by_contra! h
          exact correct (funext h)
        exact ⟨length x, fun fit _ => (hx (fit x le_rfl)).elim⟩
    obtain ⟨b, hb⟩ := one
    refine ⟨max a b, ?_⟩
    intro s hs fit valid
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hb (fun x hx => fit x (hx.trans (le_max_right ..))) (D.restrict (le_max_right ..) valid)
    · exact ha s hs (fun x hx => fit x (hx.trans (le_max_left ..))) (D.restrict (le_max_left ..) valid)

theorem identify {f} (r : W.Run f) (h : W.FiniteDescriptions D r) :
    Expresses D f ∧ W.Generalizes r := by
  obtain ⟨qs, start, hqs⟩ := h
  obtain ⟨K, hK⟩ := identification_cutoff D qs f
  have late (n : Stage) (hn : max K start < n.val) :
      Expresses D f ∧ W.Fits (r.model n) f (2 * n.val) := by
    have hk : K ≤ n.val := by omega
    obtain ⟨q, hq, fits, valid⟩ := hqs n (by omega)
    have train := r.trained n
    change W.Fits (r.model n) f n.val at train
    obtain ⟨eq, allValid⟩ := hK q hq (fun x hx =>
      (fits x (by omega) 0 (by omega)).symm.trans (train x (by omega) 0 (by omega)))
      (D.restrict (by omega) valid)
    exact ⟨⟨q, eq, allValid⟩, eq ▸ fits⟩
  exact ⟨(late ⟨max K start + 1, by omega⟩ (Nat.lt_succ_self _)).1,
    max K start, fun n hn => (late n hn).2⟩

/-- Theorem 7 given the two transformer translations. The first is the bounded
finite-window witness construction. The second is the finite-description
consequence of the reverse translation with a uniform locality cutoff. -/
theorem theorem7_of_translations (f : Task σ)
    (witness : Expresses D f → ∃ C : ℝ, ∀ n, ∃ t ∈ W.Training f n, W.cost t ≤ C)
    (translate : ∀ r : W.Run f, W.Bounded r → W.FiniteDescriptions D r) :
    Expresses D f ↔ Nonempty (W.Run f) ∧ ∀ r : W.Run f, W.Bounded r ∧ W.Generalizes r := by
  constructor
  · intro hf
    obtain ⟨C, hC⟩ := witness hf
    refine ⟨W.exists_run (fun n => (hC n).imp fun _ h => h.1), ?_⟩
    intro r
    have bound : W.Bounded r := by
      refine ⟨C + 1, fun n => ?_⟩
      obtain ⟨t, ht, hc⟩ := hC n
      have hn : (1 : ℝ) ≤ n.val := by exact_mod_cast n.property
      exact (r.nearMin n).trans (add_le_add ((W.optimum_le ht).trans hc) (one_div_le_one_div_of_le zero_lt_one hn) |>.trans (by norm_num))
    exact ⟨bound, (W.identify D r (translate r bound)).2⟩
  · rintro ⟨⟨r⟩, all⟩
    exact (W.identify D r (translate r (all r).1)).1

end WindowFamily
end Huang
