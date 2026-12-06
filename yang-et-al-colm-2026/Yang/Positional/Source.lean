import Yang.Positional.HuangSemantics

/-! Building Huang terms for observations of nonempty prefixes. The separate
empty-word bit in Huang's program type is supplied at the language interface. -/
namespace Yang.Positional
open Huang.CRASP
variable {A : Type} [DecidableEq A]

def SourceBit (P : (ℕ → A) → ℕ → Prop) := ∃ T : Term A .bit,
  ∀ s i, 0 < i → (T.eval s i = true ↔ P s i)

def SourceInt (v : (ℕ → A) → ℕ → ℤ) := ∃ T : Term A .count,
  ∀ s i, 0 < i → T.eval s i = v s i

namespace SourceBit

theorem congr {P R : (ℕ → A) → ℕ → Prop} (p : SourceBit P)
    (eq : ∀ s i, 0 < i → (P s i ↔ R s i)) : SourceBit R := by
  obtain ⟨t, h⟩ := p
  exact ⟨t, fun s i hi => (h s i hi).trans (eq s i hi)⟩

theorem const (p : Prop) : SourceBit (fun (_ : ℕ → A) _ => p) := by
  classical
  by_cases h : p
  · exact ⟨.truth, by simp [Term.eval, Nat.pos_iff_ne_zero, h]⟩
  · exact ⟨.neg .truth, by simp [Term.eval, h]⟩

theorem neg {P : (ℕ → A) → ℕ → Prop} (p : SourceBit P) : SourceBit (fun s i => ¬P s i) := by
  obtain ⟨t, h⟩ := p
  exact ⟨.neg t, fun s i hi => by simp [Term.eval, hi.ne', ← h s i hi]⟩

theorem conj {P R : (ℕ → A) → ℕ → Prop} (p : SourceBit P) (r : SourceBit R) :
    SourceBit (fun s i => P s i ∧ R s i) := by
  obtain ⟨t, h⟩ := p
  obtain ⟨u, j⟩ := r
  exact ⟨.conj t u, fun s i hi => by simp [Term.eval, h s i hi, j s i hi]⟩

theorem disj {P R : (ℕ → A) → ℕ → Prop} (p : SourceBit P) (r : SourceBit R) :
    SourceBit (fun s i => P s i ∨ R s i) := by
  classical
  simpa only [not_and_or, not_not] using (p.neg.conj r.neg).neg

theorem existsF {I : Type} [Fintype I] {P : I → (ℕ → A) → ℕ → Prop}
    (h : ∀ i, SourceBit (P i)) : SourceBit (fun s n => ∃ i, P i s n) := by
  classical
  have H (t : Finset I) : SourceBit (fun s n => ∃ i ∈ t, P i s n) := by
    induction t using Finset.induction_on with
    | empty => simpa using (const (A := A) False)
    | @insert i t hi ih => simpa only [Finset.exists_mem_insert] using (h i).disj ih
  simpa using H Finset.univ

theorem forallF {I : Type} [Fintype I] {P : I → (ℕ → A) → ℕ → Prop}
    (h : ∀ i, SourceBit (P i)) : SourceBit (fun s n => ∀ i, P i s n) := by
  classical
  simpa only [not_exists, not_not] using (existsF (fun i => (h i).neg)).neg

theorem lag {P : (ℕ → A) → ℕ → Prop} (p : SourceBit P) (k : ℕ) :
    SourceBit (fun s i => k < i ∧ P s (i-k)) := by
  obtain ⟨t, h⟩ := p
  refine ⟨.le .one (.localCount {k} t), ?_⟩
  intro s i hi
  by_cases hk : k < i
  · simp only [Term.eval, Finset.sum_singleton, decide_eq_true_eq, hi.ne', if_false, hk, decide_true, Bool.true_and, true_and]
    rw [← h s (i-k) (by omega)]
    cases t.eval s (i-k) <;> simp [hi.ne']
  · simp only [Term.eval, Finset.sum_singleton, hi.ne', if_false, decide_eq_true_eq, hk, decide_false, Bool.false_and, Bool.false_eq_true, false_and, true_and]
    simp [hi.ne']

theorem token (a : A) : SourceBit (fun s i => s i = a) :=
  ⟨.token a, fun _ _ hi => by simp [Term.eval, hi.ne']⟩

theorem residue (p : ℕ) (hp : 0 < p) (r : ℕ) : SourceBit (fun (_ : ℕ → A) i => i%p=r) :=
  ⟨.position ⟨⟨p, hp⟩, fun i => decide (i%p=r), fun i => by simp⟩,
    fun _ _ hi => by simp [Term.eval, hi.ne']⟩

end SourceBit

namespace SourceInt

theorem zero : SourceInt (fun (_ : ℕ → A) _ => 0) :=
  ⟨.sub .one .one, by simp [Term.eval]⟩

theorem add {v w : (ℕ → A) → ℕ → ℤ} (p : SourceInt v) (q : SourceInt w) :
    SourceInt (fun s i => v s i + w s i) := by
  obtain ⟨t, h⟩ := p
  obtain ⟨u, j⟩ := q
  exact ⟨.add t u, fun s i hi => congrArg₂ (·+·) (h s i hi) (j s i hi)⟩

theorem neg {v : (ℕ → A) → ℕ → ℤ} (p : SourceInt v) : SourceInt (fun s i => -v s i) := by
  obtain ⟨t, h⟩ := p
  obtain ⟨z, hz⟩ := zero (A := A)
  exact ⟨.sub z t, fun s i hi => by simp [Term.eval, hz s i hi, h s i hi]⟩

theorem scale {v : (ℕ → A) → ℕ → ℤ} (p : SourceInt v) (z : ℤ) : SourceInt (fun s i => z*v s i) := by
  have ncase (n : ℕ) : SourceInt (fun s i => (n:ℤ)*v s i) := by
    induction n with
    | zero => simpa using (zero (A := A))
    | succ n ih => simpa [add_mul] using ih.add p
  cases z with
  | ofNat n => exact ncase n
  | negSucc n => simpa only [Int.negSucc_eq, Nat.cast_succ, neg_mul] using (ncase (n+1)).neg

theorem literal (z : ℤ) : SourceInt (fun (_ : ℕ → A) _ => z) := by
  have one : SourceInt (fun (_ : ℕ → A) _ => 1) := ⟨.one, fun s i h => by simp [Term.eval, h.ne']⟩
  simpa using one.scale z

theorem finite_sum {I : Type} [Fintype I] {f : I → (ℕ → A) → ℕ → ℤ}
    (p : ∀ x, SourceInt (f x)) : SourceInt (fun s i => ∑ x, f x s i) := by
  classical
  have H (t : Finset I) : SourceInt (fun s i => ∑ x ∈ t, f x s i) := by
    induction t using Finset.induction_on with
    | empty => simpa using (zero (A := A))
    | @insert x t hx ih => simpa [hx] using (p x).add ih
  exact H _

theorem le {v w : (ℕ → A) → ℕ → ℤ} (p : SourceInt v) (q : SourceInt w) :
    SourceBit (fun s i => v s i ≤ w s i) := by
  obtain ⟨t, h⟩ := p
  obtain ⟨u, j⟩ := q
  exact ⟨.le t u, fun s i hi => by simp [Term.eval, hi.ne', h s i hi, j s i hi]⟩

/-- Count a definable event at the real positions 1 through i. -/
theorem count {P : (ℕ → A) → ℕ → Prop} [∀ s i, Decidable (P s i)] (p : SourceBit P) :
    SourceInt (fun s i => ∑ j ∈ Finset.range i, if P s (j+1) then 1 else 0) := by
  obtain ⟨t, h⟩ := p
  refine ⟨.count t, ?_⟩
  intro s i _
  rw [Term.eval, Finset.sum_range_succ']
  simp only [t.eval_sos s, Bool.false_eq_true, if_false, add_zero]
  exact Finset.sum_congr rfl (fun j _ => if_congr (h s (j+1) (by omega)) rfl rfl)

end SourceInt
end Yang.Positional
