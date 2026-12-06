import Yang.Positional.Stable
import Yang.Positional.BlockCode

namespace Yang.Positional
variable {A : Type}

abbrev Chunk (A : Type) (d : ℕ) := {w : List A // w.length = d}
abbrev Tail (A : Type) (d : ℕ) := {w : List A // w.length < d}

instance [Fintype A] [LinearOrder A] (d : ℕ) : Fintype (Chunk A d) :=
  Fintype.ofFinset (words A d).toFinset (by intro w; simp; rfl)

instance [Fintype A] [LinearOrder A] (d : ℕ) : Fintype (Tail A d) :=
  Fintype.ofFinset ((List.range d).flatMap (words A)).toFinset (by intro w; simp; rfl)

def split (d : ℕ) : List A → List A × List (Chunk A d)
  | [] => ([], [])
  | a :: w =>
    let (t, bs) := split d w
    if eq : (a::t).length = d then ([], ⟨a::t, eq⟩ :: bs) else (a::t, bs)

theorem split_join (d : ℕ) (w : List A) :
    (split d w).1 ++ (split d w).2.flatMap Subtype.val = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [split]; split <;> simpa using ih

theorem split_lt {d : ℕ} (hd : 0 < d) (w : List A) : (split d w).1.length < d := by
  induction w with
  | nil => exact hd
  | cons a w ih =>
    simp only [split]
    split <;> simp_all
    omega

theorem split_mod {d : ℕ} (hd : 0 < d) (w : List A) :
    (split d w).1.length = w.length % d := by
  have H (bs : List (Chunk A d)) : (bs.flatMap Subtype.val).length = d * bs.length := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      rw [List.flatMap_cons, List.length_append, ih, b.property, List.length_cons, Nat.mul_succ, Nat.add_comm]
  have hw := congrArg List.length (split_join d w)
  rw [List.length_append, H] at hw
  conv_rhs => rw [← hw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (split_lt hd _)]

private theorem split_take (d : ℕ) (w : List A) :
    w.take (split d w).1.length = (split d w).1 ∧
    (w.drop (split d w).1.length).take d =
      ((split d w).2.head?.map Subtype.val).getD [] := by
  generalize eq : split d w = parts
  obtain ⟨t, bs⟩ := parts
  have hw := split_join d w
  rw [eq] at hw
  change t ++ bs.flatMap Subtype.val = w at hw
  subst w
  simp only [List.take_left, List.drop_left, true_and]
  cases bs with
  | nil => simp
  | cons b bs => exact List.take_left' b.property

/-- At a physical position, the unfinished block and the previous complete block
depend only on the last 2d letters and the length modulo d. -/
theorem split_window {d : ℕ} (hd : 0 < d) :
    Window (fun w : List A => ((split d w).1, (split d w).2.head?)) := by
  refine ⟨2*d, d, hd, ?_⟩
  intro h l r hk hm
  let u := h++l
  let v := h++r
  have eq : u.length % d = v.length % d := by simpa [u, v] using hm.add_left h.length
  have lu := split_mod hd u
  have lv := split_mod hd v
  have e : (split d u).1.length = (split d v).1.length := by omega
  have lt := split_lt hd u
  obtain ⟨tu, bu⟩ := split_take d u
  obtain ⟨tv, bv⟩ := split_take d v
  rw [← e] at tv bv
  have htake (i : ℕ) (hi : i ≤ h.length) : u.take i = v.take i := by
    simp [u, v, List.take_append_of_le_length hi]
  have b := htake ((split d u).1.length + d) (by omega)
  have be : ((split d u).2.head?.map Subtype.val).getD [] =
      ((split d v).2.head?.map Subtype.val).getD [] := by
    rw [← bu, ← bv, List.take_drop, List.take_drop, b]
  refine Prod.ext (tu.symm.trans ((htake _ (by omega)).trans tv)) ?_
  change (split d u).2.head? = (split d v).2.head?
  cases hu : (split d u).2.head? <;> cases hv : (split d v).2.head? <;> simp [hu, hv] at be ⊢
  all_goals first
    | exact Subtype.ext be
    | rename_i b; have := b.property; simp_all

def emitChunk (d : ℕ) (s : List A × Option (Chunk A d)) (a : A) : Option (Edge (Chunk A d)) :=
  if h : (a::s.1).length = d then some (s.2, ⟨a::s.1, h⟩) else none

def chunkTag (d : ℕ) (w : List A) := emitChunk d ((split d w).1, (split d w).2.head?)

theorem encoded_chunks (d : ℕ) (w : List A) :
    (encode (chunkTag d) w).flatMap Option.toList = edges (split d w).2 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : (split d w).1.length+1 = d <;>
      simp [split, encode, chunkTag, emitChunk, h, ih, edges]

theorem of_chunk_tests [Fintype A] [LinearOrder A] {d : ℕ} (hd : 0 < d) (f : List A → Bool)
    (test : ∀ t : Tail A d, OnEdges (fun bs : List (Chunk A d) => f (t.val ++ bs.flatMap Subtype.val))) :
    Enriched f := by
  classical
  choose g pg hg using test
  let sig (t : Tail A d) (w : List A) := g t (edges (split d w).2)
  have ps (t : Tail A d) : Enriched (sig t) :=
    ⟨_, inferInstance, chunkTag d, _, (split_window hd).map (emitChunk d),
      plain_flatMap (pg t) Option.toList, fun w => congrArg (g t) (encoded_chunks d w)⟩
  let tail (w : List A) : Tail A d := ⟨(split d w).1, split_lt hd w⟩
  have ht : Window tail := by
    obtain ⟨k, p, hp, H⟩ := split_window (A := A) hd
    exact ⟨k, p, hp, fun w l r hk hm => Subtype.ext (congrArg (Prod.fst (β := Option (Chunk A d))) (H w l r hk hm))⟩
  apply ((Enriched.of_window ht).combine (Enriched.table false ps) (fun t table => table t)).congr
  intro w
  change g (tail w) (edges (split d w).2) = _
  rw [hg]
  exact congrArg f (split_join d w)

end Yang.Positional
