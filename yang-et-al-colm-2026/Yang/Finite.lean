import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.ByContra

namespace Yang

/-- Iterate an inflationary transformation of a finite set up to its first fixed point. -/
def close {X : Type} [Fintype X] [DecidableEq X] (step : Finset X → Finset X)
    (inc : ∀ s, s ⊆ step s) (s : Finset X) : Finset X :=
  if _h : step s = s then s else close step inc (step s)
termination_by Fintype.card X - s.card
decreasing_by
  have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc s, Ne.symm _h⟩)
  have := Finset.card_le_univ (step s)
  omega

theorem close_spec {X : Type} [Fintype X] [DecidableEq X] {step : Finset X → Finset X}
    (inc : ∀ s, s ⊆ step s) (s : Finset X) {P : Finset X → Prop}
    (hs : P s) (next : ∀ t, P t → P (step t)) :
    P (close step inc s) ∧ step (close step inc s) = close step inc s := by
  induction s using close.induct step inc with
  | case1 s h => rw [close.eq_1, dif_pos h]; exact ⟨hs, h⟩
  | case2 s h ih => rw [close.eq_1, dif_neg h]; exact ih (next _ hs)

variable {Q : Type} [Fintype Q] [LinearOrder Q]

structure Table (X Y : Type) where
  entries : List (X × Y)
  fallback : X → Y

def Table.get {X Y : Type} [DecidableEq X] (t : Table X Y) (x : X) : Y :=
  match t.entries.lookup x with
  | some y => y
  | none => t.fallback x

/-- Store the evaluated entries as data so subsequent lookups reuse the table. -/
def tabulate {X Y : Type} [Fintype X] [LinearOrder X] (f : X → Y) : Table X Y :=
  ⟨(Finset.univ.sort (α := X) (· ≤ ·)).map (fun x => (x, f x)), f⟩

@[simp] theorem get_tabulate {X Y : Type} [Fintype X] [LinearOrder X] (f : X → Y) (x : X) :
    (tabulate f).get x = f x := by
  have H (l : List X) {y : Y} (h : (l.map (fun i => (i, f i))).lookup x = some y) : y = f x := by
    induction l with
    | nil => simp at h
    | cons i l ih =>
      by_cases he : i = x
      · subst i; simpa using h.symm
      · have hb : (x == i) = false := beq_eq_false_iff_ne.mpr (Ne.symm he)
        exact ih (by simpa [List.lookup_cons, hb] using h)
  unfold tabulate Table.get
  split
  · exact H _ (by assumption)
  · rfl

abbrev Vec (Q : Type) := Q → ℤ
abbrev Row (Q : Type) := Vec Q →ₗ[ℤ] ℤ

def unitVec (i : Q) : Vec Q := fun j => if i = j then 1 else 0

theorem expand_vec (x : Vec Q) : x = ∑ i, x i • unitVec i := by
  ext j
  simp [unitVec, Finset.sum_apply, apply_ite]

theorem row_zero (f : Row Q) (h : ∀ i, f (unitVec i) = 0) (x : Vec Q) : f x = 0 := by
  rw [expand_vec x, map_sum]
  simp only [map_smul, h, smul_zero, Finset.sum_const_zero]

/-- Fraction-free elimination. The columns of the returned map lie in the kernel
of every row. On their common kernel it acts by a nonzero integer scalar. -/
def eliminate : List (Row Q) → (Vec Q →ₗ[ℤ] Vec Q)
  | [] => LinearMap.id
  | row :: rest =>
    let P := eliminate rest
    let f := row.comp P
    match (Finset.univ.sort (· ≤ ·) : List Q).find? (fun i => f (unitVec i) != 0) with
    | none => P
    | some i => f (unitVec i) • P - f.smulRight (P (unitVec i))

theorem eliminate_spec (rows : List (Row Q)) :
    (∀ x r, r ∈ rows → r (eliminate rows x) = 0) ∧
    ∃ k : ℤ, k ≠ 0 ∧ ∀ x, (∀ r ∈ rows, r x = 0) → eliminate rows x = k • x := by
  induction rows with
  | nil => exact ⟨by simp, 1, one_ne_zero, by simp [eliminate]⟩
  | cons r rs ih =>
    obtain ⟨valid, k, hk, scale⟩ := ih
    let P := eliminate rs
    let f := r.comp P
    cases h : (Finset.univ.sort (· ≤ ·) : List Q).find? (fun i => f (unitVec i) != 0) with
    | none =>
      dsimp only [f, P] at h
      simp only [eliminate, h]
      have hz (i : Q) : f (unitVec i) = 0 := by
        have := (List.find?_eq_none.mp h) i (by simp)
        simpa [f, P] using this
      refine ⟨?_, k, hk, ?_⟩
      · intro x s hs
        rcases List.mem_cons.mp hs with eq | mem
        · subst s
          exact row_zero f hz x
        · exact valid x s mem
      · intro x hx
        exact scale x (fun s hs => hx s (List.mem_cons_of_mem _ hs))
    | some i =>
      dsimp only [f, P] at h
      simp only [eliminate, h]
      have hn : f (unitVec i) ≠ 0 := by simpa [f, P] using List.find?_some h
      refine ⟨?_, f (unitVec i) * k, mul_ne_zero hn hk, ?_⟩
      · intro x s hs
        rcases List.mem_cons.mp hs with eq | mem
        · subst s
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.comp_apply, map_sub, map_smul, smul_eq_mul, mul_comm, sub_self]
        · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, map_sub, map_smul, valid _ _ mem, smul_zero, sub_zero]
      · intro x hx
        have hx' := scale x (fun s hs => hx s (List.mem_cons_of_mem _ hs))
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
          LinearMap.comp_apply, hx', map_smul, hx r (by simp), smul_zero, zero_smul, sub_zero,
          f, P, mul_smul]

def separates (rows : List (Row Q)) (p q : Q) : Bool :=
  decide (∃ i : Q, eliminate rows (unitVec i) p ≠ eliminate rows (unitVec i) q)

def coord (p : Q) : Row Q := LinearMap.proj p

theorem separates_iff (rows : List (Row Q)) (p q : Q) :
    separates rows p q = true ↔ ∃ V : Vec Q, (∀ r ∈ rows, r V = 0) ∧ V p ≠ V q := by
  simp only [separates, decide_eq_true_eq]
  obtain ⟨hv, k, hk, hscale⟩ := eliminate_spec rows
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, hv (unitVec i), hi⟩
  · rintro ⟨V, hV, hne⟩
    by_contra! h
    let f := (coord p - coord q).comp (eliminate rows)
    have hz := row_zero f (fun i => sub_eq_zero.mpr (h i)) V
    change (eliminate rows V) p - (eliminate rows V) q = 0 at hz
    rw [hscale V hV] at hz
    change k * V p - k * V q = 0 at hz
    exact hne (mul_left_cancel₀ hk (sub_eq_zero.mp hz))

end Yang
