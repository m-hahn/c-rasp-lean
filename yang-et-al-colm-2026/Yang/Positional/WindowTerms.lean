import Yang.Positional.Source

namespace Yang.Positional
variable {A B : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
private theorem history_get (s : ℕ → A) (i j : ℕ) :
    (history s i)[j]? = if j < i then some (s (i-j)) else none := by
  induction i generalizing j with
  | zero => simp [history]
  | succ i ih => cases j <;> simp [history, ih]

omit [Fintype A] in
private theorem read_lag (j : ℕ) (x : Option A) :
    SourceBit (fun s i => (history s i)[j]? = x) := by
  cases x with
  | some a =>
    apply ((SourceBit.token a).lag j).congr
    intro s i hi
    rw [history_get]
    by_cases h : j < i <;> simp [h]
  | none =>
    apply ((SourceBit.const (A := A) True).lag j).neg.congr
    intro s i hi
    rw [history_get]
    by_cases h : j < i <;> simp [h]

omit [Fintype A] [DecidableEq A] in
private theorem window_key {f : List A → B} {k p : ℕ}
    (loc : ∀ h l r : List A, k ≤ h.length → Nat.ModEq p l.length r.length →
      f (h++l) = f (h++r)) {u v : List A} (hm : Nat.ModEq p u.length v.length)
    (ht : u.take k = v.take k) : f u = f v := by
  have lens := congrArg List.length ht
  simp only [List.length_take] at lens
  by_cases hk : k ≤ u.length
  · have hk' : k ≤ v.length := by omega
    let l := u.drop k
    let r := v.drop k
    have hu : k+l.length = u.length := by dsimp [l]; simp; omega
    have hv : k+r.length = v.length := by dsimp [r]; simp; omega
    have phase : Nat.ModEq p l.length r.length := by
      rw [← hu, ← hv] at hm
      exact Nat.ModEq.add_left_cancel' k hm
    have eq := loc (u.take k) l r (by simp [hk]) phase
    change f (u.take k ++ u.drop k) = f (u.take k ++ v.drop k) at eq
    rw [List.take_append_drop, ht, List.take_append_drop] at eq
    exact eq
  · have hu : u.length ≤ k := by omega
    have hv : v.length ≤ k := by omega
    rw [List.take_of_length_le hu, List.take_of_length_le hv] at ht
    rw [ht]

/-- Every finite window and periodic readout can be written with Huang's
position predicates, singleton local lags and finite Boolean operations. -/
theorem source_window {f : List A → B} (h : Window f) (y : B) :
    SourceBit (fun s i => f (history s i) = y) := by
  classical
  obtain ⟨k, p, hp, loc⟩ := h
  let key (w : List A) : Fin p × (Fin k → Option A) :=
    (⟨w.length%p, Nat.mod_lt _ hp⟩, fun j => w[j.val]?)
  have same {u v : List A} (e : key u = key v) : f u = f v := by
    apply window_key (u := u) (v := v) loc (congrArg (fun z : Fin p × (Fin k → Option A) => z.1.val) e)
    apply List.ext_getElem?
    intro j
    by_cases hj : j < k
    · simpa only [List.getElem?_take_of_lt hj] using congrArg (fun z => z.2 ⟨j, hj⟩) e
    · simp [List.getElem?_take, hj]
  let good (z : Fin p × (Fin k → Option A)) := ∃ v, key v = z ∧ f v = y
  have matchKey (z : Fin p × (Fin k → Option A)) : SourceBit (fun s i => key (history s i) = z) := by
    have cell := SourceBit.forallF (fun j : Fin k => read_lag j.val (z.2 j))
    apply ((SourceBit.residue p hp z.1.val).conj cell).congr
    intro s i _
    constructor
    · rintro ⟨a, b⟩
      exact Prod.ext (Fin.ext (by simpa [key] using a)) (funext b)
    · intro e
      exact ⟨by simpa [key] using congrArg (fun z => z.1.val) e,
        fun j => congrArg (fun z => z.2 j) e⟩
  apply (SourceBit.existsF (fun z => (matchKey z).conj (SourceBit.const (good z)))).congr
  intro s i _
  exact ⟨fun ⟨_, he, v, hv, hy⟩ => (same (he.trans hv.symm)).trans hy,
    fun hy => ⟨_, rfl, _, rfl, hy⟩⟩

end Yang.Positional
