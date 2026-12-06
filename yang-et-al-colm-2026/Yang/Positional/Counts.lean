import Yang.Positional.Operations

namespace Yang.Positional
variable {A : Type} [Fintype A]

/-- A count-register value is a finite choice of affine expressions in prefix
counts. Both the bounded offset and the per-position increment may be signals. -/
structure Affine (A : Type) where
  offset : List A → ℤ
  inc : List A → ℤ
  offset_ok : Enriched offset
  inc_ok : Enriched inc

def Affine.value (e : Affine A) (w : List A) := e.offset w + sumSignal e.inc w

def Numeric (f : List A → ℤ) := ∃ (I : Type) (_ : Fintype I) (sel : List A → I) (e : I → Affine A),
  Enriched sel ∧ ∀ w, (e (sel w)).value w = f w

namespace Numeric

theorem affine (e : Affine A) : Numeric e.value :=
  ⟨Unit, inferInstance, fun _ => (), fun _ => e, Enriched.plain (Plain.const ()), fun _ => rfl⟩

omit [Fintype A] in
theorem congr {f g : List A → ℤ} (p : Numeric f) (eq : ∀ w, f w = g w) : Numeric g :=
  funext eq ▸ p

theorem bounded {f : List A → ℤ} (p : Enriched f) : Numeric f := by
  apply (affine ⟨f, fun _ => 0, p, Enriched.plain (Plain.const 0)⟩).congr
  intro w
  have H : sumSignal (fun _ : List A => (0:ℤ)) w = 0 := by induction w <;> simp [sumSignal, *]
  simp [Affine.value, H]

theorem sum {f : List A → ℤ} (p : Enriched f) : Numeric (sumSignal f) := by
  apply (affine ⟨fun _ => 0, f, Enriched.plain (Plain.const 0), p⟩).congr
  simp [Affine.value]

omit [Fintype A] in
theorem add {f g : List A → ℤ} (p : Numeric f) (q : Numeric g) : Numeric (fun w => f w + g w) := by
  obtain ⟨I, _, s, e, ps, he⟩ := p
  obtain ⟨J, _, t, b, pt, hb⟩ := q
  let row (ij : I × J) : Affine A :=
    ⟨_, _, (e ij.1).offset_ok.combine (b ij.2).offset_ok (·+·),
      (e ij.1).inc_ok.combine (b ij.2).inc_ok (·+·)⟩
  refine ⟨I × J, inferInstance, _, row, ps.combine pt Prod.mk, ?_⟩
  intro w
  simp only [← he w, ← hb w, Affine.value, row, sumSignal_add]
  omega

omit [Fintype A] in
theorem neg {f : List A → ℤ} (p : Numeric f) : Numeric (fun w => -f w) := by
  obtain ⟨I, inst, s, e, ps, he⟩ := p
  let row (i : I) : Affine A := ⟨_, _, (e i).offset_ok.map (-·), (e i).inc_ok.map (-·)⟩
  exact ⟨I, inst, s, row, ps, by intro w; simp [← he w, Affine.value, row, sumSignal_neg, neg_add, add_comm]⟩

omit [Fintype A] in
theorem branch {b : List A → Bool} {f g : List A → ℤ} (pb : Enriched b) (p : Numeric f) (q : Numeric g) :
    Numeric (fun w => if b w then f w else g w) := by
  obtain ⟨I, _, s, e, ps, he⟩ := p
  obtain ⟨J, _, t, j, pt, hj⟩ := q
  let choose (b : Bool) (x : I × J) : Sum I J := if b then .inl x.1 else .inr x.2
  exact ⟨_, inferInstance, _, Sum.elim e j, pb.combine (ps.combine pt Prod.mk) choose,
    fun w => by dsimp [choose]; split <;> simp [he, hj]⟩

theorem nonneg {f : List A → ℤ} (p : Numeric f) : Enriched (fun w => decide (0 ≤ f w)) := by
  obtain ⟨I, _, s, e, ps, he⟩ := p
  have bits (i : I) := (e i).inc_ok.sum_test ((e i).offset_ok.map (-·))
  apply (ps.combine (Enriched.table false bits) (fun i t => t i)).congr
  intro w
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ← he w, Affine.value]
  omega

theorem le {f g : List A → ℤ} (p : Numeric f) (q : Numeric g) : Enriched (fun w => decide (f w ≤ g w)) := by
  apply ((q.add p.neg).nonneg).congr
  intro w
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]; omega

end Numeric
end Yang.Positional
