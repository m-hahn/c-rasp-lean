import Yang.Decision
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Find

namespace Yang.Positional
variable {A Q : Type} [Fintype A] [Fintype Q] [DecidableEq Q] (δ : Q → A → Q)

/-- Transformations induced by all words of exactly n letters. -/
def actions : ℕ → Finset (Q → Q)
  | 0 => {id}
  | n+1 => (actions n ×ˢ (Finset.univ : Finset A)).image fun t q => δ (t.1 q) t.2

theorem mem_actions (n : ℕ) (f : Q → Q) : f ∈ actions δ n ↔
    ∃ w : List A, w.length = n ∧ ∀ q, walk δ q w = f q := by
  induction n generalizing f with
  | zero =>
    simp [actions, funext_iff, walk, eq_comm]
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨⟨g, a⟩, hg, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨w, hw, H⟩ := (ih g).1 (Finset.mem_product.mp hg).1
      exact ⟨a::w, by simp [hw], fun q => by simp [walk, H]⟩
    · rintro ⟨w, hw, hf⟩
      cases w with
      | nil => simp at hw
      | cons a w =>
        apply Finset.mem_image.mpr
        exact ⟨(fun q => walk δ q w, a), Finset.mem_product.mpr
          ⟨(ih _).2 ⟨w, by simpa using hw, fun _ => rfl⟩, Finset.mem_univ _⟩, funext hf⟩

private theorem move_eq {i j : ℕ} (h : actions δ i = actions δ j) (n : ℕ) :
    actions δ (i+n) = actions δ (j+n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact congrArg (fun s => (s ×ˢ (Finset.univ : Finset A)).image (fun t q => δ (t.1 q) t.2)) ih

private theorem stable_exists : ∃ d : ℕ, 0 < d ∧ actions δ d = actions δ (d+d) := by
  classical
  have coll : ∃ i j : ℕ, i < j ∧ actions δ i = actions δ j := by
    obtain ⟨i, j, h, eq⟩ := Finite.exists_ne_map_eq_of_infinite (actions δ)
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨i, j, h, eq⟩
    · exact ⟨j, i, h, eq.symm⟩
  obtain ⟨i, j, hij, H⟩ := coll
  let k := j-i
  have hk : 0 < k := by dsimp [k]; omega
  have shift (n : ℕ) (hn : i ≤ n) : actions δ n = actions δ (n+k) := by
    convert move_eq δ H (n-i) using 1 <;> congr 1 <;> dsimp [k] <;> omega
  have many (n t : ℕ) (hn : i ≤ n) : actions δ n = actions δ (n+t*k) := by
    induction t with
    | zero => simp
    | succ t ih => simpa [Nat.succ_mul, Nat.add_assoc] using ih.trans (shift (n+t*k) (by omega))
  let d := (i+1)*k
  have hd : i+1 ≤ d := Nat.le_mul_of_pos_right _ hk
  exact ⟨d, by omega, many d (i+1) (by omega)⟩

/-- Least positive length whose set of actions is closed under doubling. -/
def blockSize := Nat.find (stable_exists δ)

theorem blockSize_spec : 0 < blockSize δ ∧ actions δ (blockSize δ) = actions δ (blockSize δ + blockSize δ) :=
  Nat.find_spec (stable_exists δ)

theorem actions_multiple (n : ℕ) :
    actions δ (blockSize δ) = actions δ ((n+1)*blockSize δ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let d := blockSize δ
    have H := move_eq δ (blockSize_spec δ).2 (n*d)
    convert ih.trans (show actions δ ((n+1)*d) = actions δ ((n+1+1)*d) from ?_) using 1
    convert H using 1 <;> congr 1 <;> simp [d, Nat.add_mul] <;> omega

/-- Word enumeration is used only for the final fragment shorter than a block. -/
def words (A : Type) [Fintype A] [LinearOrder A] : ℕ → List (List A)
  | 0 => [[]]
  | n+1 => (enum A).flatMap fun a => (words A n).map (a :: ·)

@[simp] theorem mem_words [LinearOrder A] (n : ℕ) (w : List A) : w ∈ words A n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih => cases w <;> simp [words, ih]

end Yang.Positional
