import Yang.Positional.Encoding

namespace Yang.Positional
variable {A B C D : Type}

abbrev Edge (B : Type) := Option B × B

def edges (bs : List B) := encode (fun v b => (v.head?, b)) bs

def endBlock [DecidableEq B] : List (Edge B) → Option (Option B) :=
  pathEnd Prod.fst (fun e => some e.2) none

theorem end_edges [DecidableEq B] (bs : List B) : endBlock (edges bs) = some bs.head? := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (if endBlock (edges bs) = some bs.head? then _ else _) = _
    rw [if_pos ih]; rfl

theorem plain_end [Fintype B] [DecidableEq B] : Plain (endBlock (B := B)) := plain_pathEnd ..

def OnEdges (f : List B → C) := ∃ g : List (Edge B) → C, Plain g ∧ ∀ bs, g (edges bs) = f bs

def encodeFrom (tag : List A → A → C) (past : List A) : List A → List C
  | [] => []
  | a :: w => tag (w ++ past) a :: encodeFrom tag past w

theorem encode_append (tag : List A → A → C) (v w : List A) :
    encode tag (v ++ w) = encodeFrom tag w v ++ encode tag w := by
  induction v <;> simp [encode, encodeFrom, *]

private theorem expanded_length {h : B → List A} {m : ℕ} (hm : ∀ b, (h b).length = m) (bs : List B) :
    (bs.flatMap h).length = bs.length * m := by
  induction bs <;> simp [hm, *, Nat.succ_mul, Nat.add_comm]

/-- Pull a locally annotated computation back through a uniform block substitution.
Once the blocks exceed its window and reset its phase, the previous block is all
the boundary information needed to label the next block. -/
theorem long_blocks [Fintype B] {tag : List A → A → C} {k p : ℕ}
    (loc : ∀ u l r : List A, k ≤ u.length → Nat.ModEq p l.length r.length →
      tag (u ++ l) = tag (u ++ r))
    {g : List C → D} (pg : Plain g) (h : B → List A) {m : ℕ}
    (len : ∀ b, (h b).length = m) (hk : k ≤ m) (div : p ∣ m) (tail : List A) :
    OnEdges (fun bs => g (encode tag (tail ++ bs.flatMap h))) := by
  classical
  let prev (o : Option B) := o.elim [] h
  have off (bs : List B) (v : List A) :
      encodeFrom tag (bs.flatMap h) v = encodeFrom tag (prev bs.head?) v := by
    cases bs with
    | nil => rfl
    | cons b bs =>
      have phase : Nat.ModEq p (bs.flatMap h).length 0 := by
        simpa [Nat.ModEq, expanded_length len] using Nat.mod_eq_zero_of_dvd
          (dvd_mul_of_dvd_right div bs.length)
      induction v with
      | nil => rfl
      | cons a v ih =>
        change _ :: _ = _ :: _
        congr 1
        · have e := loc (v ++ h b) (bs.flatMap h) [] (by simp [len]; omega) phase
          simpa [List.append_assoc, prev] using congrFun e a
  let expand (e : Edge B) := encodeFrom tag (prev e.1) (h e.2)
  have he (bs : List B) : encode tag (bs.flatMap h) = (edges bs).flatMap expand := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      change encode tag (h b ++ bs.flatMap h) = expand (bs.head?, b) ++ (edges bs).flatMap expand
      rw [encode_append, off, ih]
  have pt := Plain.table (g []) (fun o => plain_flatMap (pg.future (encodeFrom tag (prev o) tail)) expand)
  let read (x : Option (Option B)) (t : Option B → D) := t (x.getD none)
  refine ⟨_, (plain_end.combine pt read), ?_⟩
  intro bs
  simp only [read, end_edges, Option.getD_some, encode_append, off, he]

end Yang.Positional
