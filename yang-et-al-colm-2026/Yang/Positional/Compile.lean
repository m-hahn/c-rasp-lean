import Yang.Positional.WindowTerms
import Yang.Positional.Decision

namespace Yang.Positional
open Huang.CRASP
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype C]

omit [Fintype C] in
private theorem label_source {tag : List A → A → C} (ht : Window tag) (c : C) :
    SourceBit (fun s i => tag (history s (i-1)) (s i) = c) := by
  let f (w : List A) := w.head?.map (tag w.tail)
  have hh : Window (fun w : List A => w.head?) := by
    refine ⟨1, 1, by decide, ?_⟩
    rintro (_|⟨a, w⟩) l r hk _ <;> simp_all
  have hp : Window (fun w => tag w.tail) := by simpa [List.drop_one] using ht.drop 1
  have hw : Window f := (hh.pair hp).map (fun x => x.1.map x.2)
  apply (source_window hw (some c)).congr
  intro s i hi
  cases i with
  | zero => omega
  | succ n => simp [f, history]

omit [Fintype A] in
private theorem previous {f : List A → B} (b : B)
    (p : SourceBit (fun s i => f (history s i) = b)) :
    SourceBit (fun s i => f (history s (i-1)) = b) := by
  have first := ((SourceBit.const (A := A) True).lag 1).neg
  apply ((p.lag 1).disj (first.conj (SourceBit.const (f [] = b)))).congr
  intro s i hi
  by_cases h : 1 < i
  · simp [h]
  · have eq : i=1 := by omega
    simp [eq, history]

/-- Simulate each ordinary counter on the locally labelled stream by a weighted
sum of Huang count registers, one for each possible previous output and label. -/
private theorem compiled {tag : List A → A → C} (ht : Window tag)
    {g : List C → B} (prog : Yang.Program C g) (y : B) :
    SourceBit (fun s i => g (encode tag (history s i)) = y) := by
  classical
  induction prog with
  | const x => exact SourceBit.const _
  | @extend X Y _ _ g prev wt cut emit ih =>
    let cell (z : X × C) (s : ℕ → A) (i : ℕ) :=
      (g (encode tag (history s (i-1))), tag (history s (i-1)) (s i)) = z
    have hc (z : X × C) : SourceBit (cell z) := by
      apply ((previous (f := fun w => g (encode tag w)) z.1 (ih z.1)).conj (label_source ht z.2)).congr
      intro s i _
      exact ⟨fun ⟨h₁, h₂⟩ => Prod.ext h₁ h₂, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
    let row (z : X × C) (s : ℕ → A) (i : ℕ) : ℤ :=
      wt z.1 z.2 * ∑ j ∈ Finset.range i, if cell z s (j+1) then 1 else 0
    have pr (z : X × C) : SourceInt (row z) := (SourceInt.count (hc z)).scale _
    have mass (s : ℕ → A) (i : ℕ) :
        (∑ z, row z s i) = total g wt (encode tag (history s i)) := by
      induction i with
      | zero => simp [row, history, encode, total]
      | succ i hi =>
        change _ = total g wt (encode tag (history s i)) + wt _ _
        rw [← hi]
        simp only [row, Finset.sum_range_succ, mul_add, Finset.sum_add_distrib]
        congr 1
        simp [cell, mul_ite]
    let check (s : ℕ → A) (i : ℕ) := decide (cut ≤ total g wt (encode tag (history s i)))
    have ck : SourceBit (fun s i => check s i = true) := by
      apply ((SourceInt.literal cut).le (SourceInt.finite_sum pr)).congr
      simp [mass, check]
    have bit (b : Bool) : SourceBit (fun s i => check s i = b) := by
      cases b with
      | true => exact ck
      | false => simpa using ck.neg
    have out (z : X × Bool) := (ih z.1).conj ((bit z.2).conj (SourceBit.const (emit z.1 z.2 = y)))
    apply (SourceBit.existsF out).congr
    intro s i _
    constructor
    · rintro ⟨⟨x, b⟩, hx, hb, hy⟩
      change emit (g (encode tag (history s i))) (check s i) = y
      rw [hx, hb]
      exact hy
    · intro he
      exact ⟨⟨_, _⟩, rfl, rfl, he⟩

/-- Characterization using the literal signed two-sorted language and
last-real-position acceptance of Huang et al., Definition 8. -/
theorem enriched_iff_huang {f : List A → Bool} :
    Enriched f ↔ ∃ p : Huang.CRASP.Program A, ∀ w, p.accepts w = f w.reverse := by
  classical
  constructor
  · rintro ⟨C, inst, tag, g, ht, pg, eq⟩
    obtain ⟨T, hT⟩ := compiled ht pg.program true
    refine ⟨⟨T, f []⟩, ?_⟩
    intro w
    cases w with
    | nil => rfl
    | cons a xs =>
      let w := a::xs
      have hh := hT (letters w a) w.length (by simp [w])
      dsimp only at hh
      rw [history_letters _ _ _ (le_refl _), List.take_length, eq] at hh
      exact Bool.eq_iff_iff.mpr hh
  · rintro ⟨p, hp⟩
    obtain ⟨g, pg, eg⟩ := normal_of_term p.output
    apply ((Enriched.of_window (longer (A := A) 0)).combine (show Enriched g from pg)
      (fun b x => if b then x else p.empty)).congr
    intro w
    have eq := hp w.reverse
    rw [List.reverse_reverse] at eq
    cases hr : w.reverse with
    | nil =>
      have hw : w = [] := by simpa using congrArg List.reverse hr
      rw [hr] at eq
      simpa [hw] using eq
    | cons a xs =>
      rw [hr] at eq
      let v := a::xs
      have hv : v.reverse = w := by simpa [v] using (congrArg List.reverse hr).symm
      have nonempty : 0 < w.length := by rw [← hv]; simp [v]
      have hh := eg (letters v a) v.length
      rw [history_letters _ _ _ (le_refl _), List.take_length, hv] at hh
      simpa [nonempty] using hh.trans eq

end Yang.Positional

namespace Yang.Automaton
variable {Q A : Type} [Fintype Q] [LinearOrder Q] [Fintype A] [LinearOrder A]

/-- Membership of an arbitrary finite DFA language in C-RASP[periodic, local].
The witness chooses all its own periods and finite sets of causal lags. -/
theorem decidePositional_correct (M : Automaton Q A) :
    M.decidePositional = true ↔
      ∃ p : Huang.CRASP.Program A, ∀ w, p.accepts w = M.accepts w := by
  rw [Positional.decidePositional_normal, Positional.enriched_iff_huang]
  simp only [walk_reverse, accepts]

def decidablePositionalDefinability (M : Automaton Q A) :
    Decidable (∃ p : Huang.CRASP.Program A, ∀ w, p.accepts w = M.accepts w) :=
  decidable_of_iff _ M.decidePositional_correct

end Yang.Automaton
