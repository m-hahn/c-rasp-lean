import Yang.Positional.Signals
import Mathlib.Data.Nat.ModEq

namespace Yang.Positional
variable {A B C D E S : Type}

/-- A periodic phase and a bounded suffix suffice to determine this observation.
Words are newest first, so the common suffix is written on the left. -/
def Window (f : List A → B) : Prop :=
  ∃ k p : ℕ, 0 < p ∧ ∀ h l r : List A, k ≤ h.length →
    Nat.ModEq p l.length r.length → f (h ++ l) = f (h ++ r)

namespace Window

theorem const (b : B) : Window (fun _ : List A => b) := ⟨0, 1, by decide, by simp⟩

theorem map {f : List A → B} (h : Window f) (g : B → C) : Window (fun w => g (f w)) := by
  obtain ⟨k, p, hp, H⟩ := h
  exact ⟨k, p, hp, fun w u v hk hm => congrArg g (H w u v hk hm)⟩

theorem pair {f : List A → B} {g : List A → C} (h : Window f) (j : Window g) :
    Window (fun w => (f w, g w)) := by
  obtain ⟨k, p, hp, H⟩ := h
  obtain ⟨m, q, hq, J⟩ := j
  refine ⟨max k m, p*q, Nat.mul_pos hp hq, ?_⟩
  intro w u v hk hm
  dsimp only
  rw [H w u v (by omega) (hm.of_dvd (dvd_mul_right ..)),
    J w u v (by omega) (hm.of_dvd (dvd_mul_left ..))]

theorem drop {f : List A → B} (h : Window f) (n : ℕ) : Window (fun w => f (w.drop n)) := by
  obtain ⟨k, p, hp, H⟩ := h
  refine ⟨n+k, p, hp, ?_⟩
  intro w u v hk hm
  simpa [List.drop_append_of_le_length (show n ≤ w.length by omega)] using
    H (w.drop n) u v (by simp; omega) hm

theorem phase (p : ℕ) (hp : 0 < p) : Window (fun w : List A => w.length % p) := by
  exact ⟨0, p, hp, fun h l r _ hm => by simpa only [List.length_append] using hm.add_left h.length⟩

end Window

/-- Label each input transition using its already read prefix. -/
def encode (tag : List A → A → C) : List A → List C
  | [] => []
  | a :: w => tag w a :: encode tag w

/-- End state of an explicitly edge-labelled path. A mismatched source invalidates the path. -/
def pathEnd [DecidableEq S] (src dst : E → S) (start : S) : List E → Option S
  | [] => some start
  | e :: w => if pathEnd src dst start w = some (src e) then some (dst e) else none

theorem plain_pathEnd [Fintype S] [DecidableEq S] (src dst : E → S) (start : S) :
    Plain (pathEnd src dst start) := by
  classical
  let indicator (x q : S) : ℤ := if x = q then 1 else 0
  let wt (q : S) (_ : Unit) (e : E) := indicator (dst e) q - indicator (src e) q
  let test (w : List E) (q : S) := decide (total (fun _ => ()) (wt q) w = 1 - indicator start q)
  have pt : Program E test := Program.table false (fun q => (Program.const ()).equals (wt q) _)
  let bad (t : S → Bool) (e : E) : ℤ := if t (src e) then 0 else 1
  let errors (w : List E) := total test bad w
  have inv (w : List E) :
      match pathEnd src dst start w with
      | none => 0 < errors w
      | some x => errors w = 0 ∧ ∀ q, total (fun _ => ()) (wt q) w = indicator x q - indicator start q := by
    induction w with
    | nil => exact ⟨rfl, by simp [total]⟩
    | cons e w ih =>
      rw [pathEnd]
      cases he : pathEnd src dst start w with
      | none =>
        rw [he] at ih
        simp only [reduceCtorEq, if_false]
        change 0 < errors w + bad (test w) e
        simp only [bad]; split <;> omega
      | some x =>
        rw [he] at ih
        obtain ⟨herr, hval⟩ := ih
        have htest (q : S) : test w q = decide (x=q) := by
          simp [test, hval, indicator]
        by_cases hx : x = src e
        · subst x
          simp only [if_true]
          constructor
          · change errors w + bad (test w) e = 0
            simp [herr, bad, htest]
          · intro q
            rw [total, hval]
            dsimp [wt]
            omega
        · simp only [Option.some.injEq, hx, if_false]
          change 0 < errors w + bad (test w) e
          simp [herr, bad, htest, hx]
  let read (t : S → Bool) (clean : Bool) : Option S :=
    if clean then (Finset.univ.toList.find? t) else none
  apply Plain.of_program
  apply (pt.combine (pt.equals bad 0) read).congr
  intro w
  have hi := inv w
  cases h : pathEnd src dst start w with
  | none =>
    rw [h] at hi
    have hn : total test bad w ≠ 0 := ne_of_gt hi
    simp [read, hn]
  | some x =>
    rw [h] at hi
    have ht (q : S) : test w q = decide (x=q) := by simp [test, hi.2, indicator]
    have clean : total test bad w = 0 := hi.1
    simp only [read, clean, decide_true, if_true]
    cases he : Finset.univ.toList.find? (test w) with
    | none =>
      have := List.find?_eq_none.mp he x (by simp)
      simp [ht] at this
    | some q =>
      have := List.find?_some he
      simp [ht] at this
      rw [this]

/-- Normal form: attach a finite periodic/window observation to each transition,
then run an ordinary prefix-counting program. -/
def Enriched (f : List A → B) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (tag : List A → A → C) (g : List C → B),
    Window tag ∧ Plain g ∧ ∀ w, g (encode tag w) = f w

namespace Enriched

theorem congr {f g : List A → B} (h : Enriched f) (eq : ∀ w, f w = g w) : Enriched g :=
  funext eq ▸ h

theorem map {f : List A → B} (h : Enriched f) (op : B → D) : Enriched (fun w => op (f w)) := by
  obtain ⟨C, i, tag, g, hw, pg, eq⟩ := h
  exact ⟨C, i, tag, _, hw, pg.map op, fun w => congrArg op (eq w)⟩

theorem plain [Fintype A] {f : List A → B} (h : Plain f) : Enriched f := by
  refine ⟨A, inferInstance, fun _ => id, f, Window.const _, h, ?_⟩
  intro w
  have he : encode (fun _ : List A => id) w = w := by induction w <;> simp [encode, *]
  rw [he]

theorem combine {f : List A → B} {g : List A → C} (p : Enriched f) (q : Enriched g) (op : B → C → D) :
    Enriched (fun w => op (f w) (g w)) := by
  classical
  obtain ⟨X, ix, u, F, hu, hF, eF⟩ := p
  obtain ⟨Y, iy, v, G, hv, hG, eG⟩ := q
  let t (w : List A) (a : A) := (u w a, v w a)
  have ht : Window t := (hu.pair hv).map (fun b a => (b.1 a, b.2 a))
  have proj {Z : Type} (π : X × Y → Z) (w : List A) :
      (encode t w).flatMap (fun e => [π e]) = encode (fun w a => π (t w a)) w := by
    induction w <;> simp [encode, *]
  exact ⟨_, inferInstance, t, _, ht,
    (plain_flatMap hF (fun e : X × Y => [e.1])).combine
      (plain_flatMap hG (fun e : X × Y => [e.2])) op,
    fun w => by dsimp only; rw [proj Prod.fst, proj Prod.snd]; exact congrArg₂ op (eF w) (eG w)⟩

theorem of_window [Fintype A] [Fintype B] {f : List A → B} (h : Window f) : Enriched f := by
  classical
  let tag (w : List A) (a : A) := (f w, f (a::w))
  have hnext : Window (fun w a => f (a::w)) := by
    obtain ⟨k, p, hp, H⟩ := h
    exact ⟨k, p, hp, fun w u v hk hm => funext (fun a => H (a::w) u v (by simp; omega) hm)⟩
  have ht : Window tag := (h.pair hnext).map (fun x a => (x.1, x.2 a))
  refine ⟨_, inferInstance, tag, _, ht, (plain_pathEnd Prod.fst Prod.snd (f [])).map (fun x => x.getD (f [])), ?_⟩
  intro w
  have hh : pathEnd Prod.fst Prod.snd (f []) (encode tag w) = some (f w) := by
    induction w <;> simp [encode, pathEnd, tag, *]
  simp [hh]

theorem table [Fintype A] {I : Type} [Fintype I] (b : B) {f : I → List A → B}
    (p : ∀ i, Enriched (f i)) : Enriched (fun w i => f i w) := by
  classical
  have H (s : Finset I) : Enriched (fun w i => if i ∈ s then f i w else b) := by
    induction s using Finset.induction_on with
    | empty => simpa using (plain (Plain.const (A := A) (fun _ : I => b)))
    | @insert i s hi ih =>
      apply (ih.combine (p i) (fun t x j => if j = i then x else t j)).congr
      intro w; funext j
      by_cases h : j = i <;> simp [h]
  simpa using H Finset.univ

end Enriched
end Yang.Positional
