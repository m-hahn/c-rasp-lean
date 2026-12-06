import Yang.Program
import Yang.Finite

set_option linter.unusedSectionVars false

namespace Yang
variable {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A] (δ : Q → A → Q)

def Reach (p q : Q) : Prop := ∃ w, walk δ p w = q

theorem reach_refl (p : Q) : Reach δ p p := ⟨[], rfl⟩
theorem reach_step (p : Q) (a : A) : Reach δ p (δ p a) := ⟨[a], rfl⟩
theorem Reach.trans {p q r : Q} : Reach δ p q → Reach δ q r → Reach δ p r := by
  rintro ⟨v, rfl⟩ ⟨w, rfl⟩
  exact ⟨w ++ v, walk_append ..⟩

def expand (s : Finset Q) : Finset Q :=
  s ∪ Finset.univ.filter (fun q => ∃ p ∈ s, ∃ a : A, δ p a = q)

def reachable (p : Q) := close (expand δ) (fun _ => Finset.subset_union_left) {p}

theorem mem_reachable (p q : Q) : q ∈ reachable δ p ↔ Reach δ p q := by
  have H := close_spec (step := expand δ) (fun _ => Finset.subset_union_left) {p}
    (P := fun s => p ∈ s ∧ ∀ x ∈ s, Reach δ p x)
    (by simp [reach_refl]) (by
      rintro s ⟨hp, hs⟩
      refine ⟨Finset.mem_union_left _ hp, ?_⟩
      intro x hx
      simp only [expand, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with hx | ⟨y, hy, a, rfl⟩
      · exact hs x hx
      · exact Reach.trans δ (hs _ hy) (reach_step δ _ _))
  refine ⟨H.1.2 q, ?_⟩
  rintro ⟨w, rfl⟩
  induction w with
  | nil => exact H.1.1
  | cons a w ih =>
    unfold reachable
    rw [← H.2]
    apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, ih, a, rfl⟩

def component (p : Q) := (reachable δ p).filter (fun q => p ∈ reachable δ q)

theorem mem_component (p q : Q) :
    q ∈ component δ p ↔ Reach δ p q ∧ Reach δ q p := by simp [component, mem_reachable]

theorem root_mem (p : Q) : p ∈ component δ p := (mem_component ..).2 ⟨reach_refl .., reach_refl ..⟩

/-- All visited states, including the initial state, belong to W. -/
def Inside (W : Finset Q) (p : Q) : List A → Prop
  | [] => p ∈ W
  | a :: w => Inside W p w ∧ walk δ p (a :: w) ∈ W

theorem Inside.last {W : Finset Q} {p : Q} {w : List A} (h : Inside δ W p w) :
    walk δ p w ∈ W := by cases w with | nil => exact h | cons => exact h.2

theorem Inside.append {W : Finset Q} {p : Q} {v w : List A} (hv : Inside δ W (walk δ p w) v)
    (hw : Inside δ W p w) : Inside δ W p (v ++ w) := by
  induction v with
  | nil => exact hw
  | cons a v ih =>
    refine ⟨ih hv.1, ?_⟩
    change walk δ p ((a :: v) ++ w) ∈ W
    rw [walk_append]
    exact hv.2

theorem inside_of_return (p : Q) {w : List A} (h : Reach δ (walk δ p w) p) :
    Inside δ (component δ p) p w := by
  induction w with
  | nil => exact root_mem ..
  | cons a w ih =>
    exact ⟨ih (Reach.trans δ (reach_step δ _ _) h), (mem_component ..).2 ⟨⟨_, rfl⟩, h⟩⟩

theorem inside_of_mem (p : Q) {w : List A} (h : walk δ p w ∈ component δ p) :
    Inside δ (component δ p) p w := inside_of_return δ p ((mem_component ..).1 h).2

end Yang
