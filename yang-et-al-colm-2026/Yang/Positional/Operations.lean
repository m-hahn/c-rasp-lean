import Yang.Positional.Encoding

namespace Yang.Positional
variable {A B C : Type}

def sumSignal (f : List A → ℤ) : List A → ℤ
  | [] => 0
  | a :: w => sumSignal f w + f (a :: w)

theorem sumSignal_add (f g : List A → ℤ) (w : List A) :
    sumSignal (fun v => f v + g v) w = sumSignal f w + sumSignal g w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [sumSignal, ih]; omega

theorem sumSignal_neg (f : List A → ℤ) (w : List A) :
    sumSignal (fun v => -f v) w = -sumSignal f w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [sumSignal, ih]; omega

theorem Enriched.sum_test {f cutoff : List A → ℤ} (pf : Enriched f) (pk : Enriched cutoff) :
    Enriched (fun w => decide (cutoff w ≤ sumSignal f w)) := by
  classical
  obtain ⟨C, i, tag, g, ht, pg, eq⟩ := pf.combine pk Prod.mk
  let next (w : List C) (a : C) := (g (a::w)).1
  have pn : Plain next := Plain.table 0 (fun a => (pg.future [a]).map Prod.fst)
  have p := pn.threshold (pg.map Prod.snd) (fun t a => t a)
  refine ⟨C, i, tag, _, ht, p, ?_⟩
  intro w
  have sums (v : List A) : total next (fun t a => t a) (encode tag v) = sumSignal f v := by
    induction v with
    | nil => rfl
    | cons a v ih =>
      change total next _ (encode tag v) + (g (encode tag (a::v))).1 = _
      rw [ih, eq]; rfl
  simp only [eq, sums]

theorem Enriched.tail {f : List A → B} (p : Enriched f) : Enriched (fun w => f w.tail) := by
  classical
  obtain ⟨C, i, tag, g, ht, pg, eq⟩ := p
  let t (w : List A) (_ : A) : Option C := w.head?.map (tag w.tail)
  have hw : Window (fun w : List A => w.head?) := by
    refine ⟨1, 1, by decide, ?_⟩
    rintro (_|⟨a, w⟩) l r hk hm <;> simp_all
  have hp : Window (fun w => tag w.tail) := by simpa [List.drop_one] using ht.drop 1
  have jt : Window t := (hw.pair hp).map (fun x _ => x.1.map x.2)
  have he (w : List A) : (encode t w).flatMap Option.toList = encode tag w.tail := by
    induction w with
    | nil => rfl
    | cons a w ih => cases w <;> simp_all [t, encode]
  exact ⟨_, inferInstance, t, _, jt, plain_flatMap pg Option.toList, fun w => (congrArg g (he w)).trans (eq _)⟩

theorem Enriched.delay {f : List A → B} (p : Enriched f) (n : ℕ) :
    Enriched (fun w => f (w.drop n)) := by
  induction n with
  | zero => simpa using p
  | succ n ih => simpa [List.drop_tail] using ih.tail

end Yang.Positional
