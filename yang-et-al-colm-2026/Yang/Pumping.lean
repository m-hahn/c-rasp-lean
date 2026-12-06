import Yang.Refinement
import Yang.Paths
import Mathlib.Tactic.Choose

/-! On arbitrarily large finite continuations from an SCC root, a suitable prefix
makes every output of a given program a function of the final partition class.
The prefix may depend on the horizon. -/

set_option linter.unusedSectionVars false

namespace Yang
variable {Q A B C : Type} [Fintype Q] [LinearOrder Q] [Fintype A] [LinearOrder A]
variable (δ : Q → A → Q) (start root : Q)

private def Respects (b : Q → B) : Prop :=
  ∀ p ∈ component δ root, ∀ q ∈ component δ root,
    (p, q) ∉ distinguished δ (component δ root) → b p = b q

private def Models (f : List A → B) (b : Q → B) (n : ℕ) (u : List A) : Prop :=
  ∀ v, v.length ≤ n → Inside δ (component δ root) root v → f (v ++ u) = b (walk δ root v)

private theorem local_sum {f : List A → B} {b : Q → B} {n : ℕ} {u : List A}
    (model : Models δ root f b n u) (wt : B → A → ℤ)
    (v : List A) (hn : v.length ≤ n) (hv : Inside δ (component δ root) root v) :
    total f wt (v ++ u) = total f wt u + cost δ (fun q => wt (b q)) root v := by
  induction v with
  | nil => simp [cost, total]
  | cons a v ih =>
    have hn' : v.length ≤ n := by simp at hn; omega
    change total f wt (v ++ u) + wt (f (v ++ u)) a = _ + (_ + _)
    rw [ih hn' hv.1, model v hn' hv.1, add_assoc]
    rfl

private theorem finite_horizons {X : Type} [Fintype X] (P : ℕ → X → Prop)
    (down : ∀ {i j x}, i ≤ j → P j x → P i x) (existsAt : ∀ n, ∃ x, P n x) :
    ∃ x, ∀ n, P n x := by
  classical
  by_contra! h
  choose limit bad using h
  obtain ⟨x, hx⟩ := existsAt (∑ x, limit x)
  exact bad x (down (Finset.single_le_sum (f := limit) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)) hx)

private theorem far_threshold (cut d : ℤ) (K : ℕ) (h : d < cut - K ∨ cut + K ≤ d) :
    ∀ x : ℤ, -(K : ℤ) ≤ x → x ≤ K → decide (cut ≤ d+x) = decide (cut ≤ d) := by
  intro x hlo hhi
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem shifted_model {f : List A → B} {b : Q → B} {n : ℕ} {u z : List A}
    (model : Models δ root f b (z.length+n) u) (hz : walk δ root z = root) :
    Models δ root f b n (z ++ u) := by
  intro v hn hv
  rw [← List.append_assoc]
  have hin := inside_of_return δ root (w := z) (by rw [hz]; exact reach_refl δ root)
  have := model (v ++ z) (by simp; omega) (Inside.append δ (by simpa only [hz] using hv) hin)
  simpa only [walk_append, hz] using this

/-- Stabilize one more threshold. A zero-drift counter is a state potential. For a
nonzero drift, choose between two prefixes far enough apart that at least one of
their counter values lies safely on one side of the threshold. -/
private theorem stabilize_layer [Fintype C] {f : List A → B} {b : Q → B}
    (hb : Respects δ root b)
    (prep : ∀ n, ∃ u, walk δ start u = root ∧ Models δ root f b n u)
    (wt : B → A → ℤ) (cut : ℤ) (emit : B → Bool → C) :
    ∃ c : Q → C, Respects δ root c ∧ ∀ n, ∃ u, walk δ start u = root ∧
      Models δ root (fun w => emit (f w) (decide (cut ≤ total f wt w))) c n u := by
  classical
  let g (w : List A) := emit (f w) (decide (cut ≤ total f wt w))
  let P (n : ℕ) (c : Q → C) := Respects δ root c ∧ ∃ u, walk δ start u = root ∧ Models δ root g c n u
  suffices hh : ∀ n, ∃ c, P n c by
    obtain ⟨c, hc⟩ := finite_horizons P (by
      rintro i j c le ⟨h, u, hu, hm⟩
      exact ⟨h, u, hu, fun v hv => hm v (hv.trans le)⟩) hh
    exact ⟨c, (hc 0).1, fun n => (hc n).2⟩
  let wgt (q : Q) := wt (b q)
  intro n
  by_cases loops : ∀ v, walk δ root v = root → cost δ wgt root v = 0
  · obtain ⟨V, hV, dV⟩ := potential_of_loops δ wgt root loops
    have comp : Compatible δ (component δ root) (distinguished δ (component δ root)) V := by
      intro p hp q hq hpq a ha ha'
      rw [dV p hp a ha, dV q hq a ha']
      exact congrArg (fun x => wt x a) (hb p hp q hq hpq)
    obtain ⟨u, hu, hm⟩ := prep n
    refine ⟨fun q => emit (b q) (decide (cut ≤ total f wt u + V q)), ?_, u, hu, ?_⟩
    · intro p hp q hq hpq
      dsimp only
      rw [hb p hp q hq hpq, fixed_compatible δ _ comp hpq]
    · intro v hn hv
      change emit (f (v ++ u)) _ = _
      rw [hm v hn hv, local_sum δ root hm wt v hn hv]
      rw [show cost δ (fun q => wt (b q)) root v = _ from hV v hv]
  · push_neg at loops
    obtain ⟨v, hv, drift⟩ := loops
    obtain ⟨K, bound⟩ := cost_bound δ wgt n
    obtain ⟨z, hz, far⟩ := large_loop δ wgt hv drift K
    obtain ⟨u, hu, hm⟩ := prep (z.length+n)
    have hzin := inside_of_return δ root (w := z) (by rw [hz]; exact reach_refl δ root)
    have hsum : total f wt (z ++ u) = total f wt u + cost δ wgt root z :=
      local_sum δ root hm wt z (by omega) hzin
    have prepare : ∃ t, walk δ start t = root ∧ Models δ root f b n t ∧
        (total f wt t < cut - K ∨ cut + K ≤ total f wt t) := by
      by_cases good : total f wt u < cut - K ∨ cut + K ≤ total f wt u
      · exact ⟨u, hu, fun w hw => hm w (by omega), good⟩
      · exact ⟨z ++ u, by rw [walk_append, hu, hz], shifted_model δ root hm hz, by omega⟩
    obtain ⟨t, ht, model, good⟩ := prepare
    refine ⟨fun q => emit (b q) (decide (cut ≤ total f wt t)), ?_, t, ht, ?_⟩
    · intro p hp q hq hpq
      dsimp only
      rw [hb p hp q hq hpq]
    · intro w hw hin
      change emit (f (w ++ t)) _ = _
      rw [model w hw hin, local_sum δ root model wt w hw hin]
      exact congrArg (emit _) (far_threshold cut _ K good _ (bound root w hw).1 (bound root w hw).2)

private theorem stabilized {f : List A → B} (prog : Program A f) (hr : Reach δ start root) :
    ∃ b : Q → B, Respects δ root b ∧ ∀ n, ∃ u, walk δ start u = root ∧ Models δ root f b n u := by
  induction prog with
  | const x =>
    obtain ⟨u, hu⟩ := hr
    exact ⟨fun _ => x, by intro _ _ _ _ _; rfl, fun _ => ⟨u, hu, by intros _ _ _; rfl⟩⟩
  | extend _ wt cut emit ih =>
    obtain ⟨b, hb, prep⟩ := ih
    exact stabilize_layer δ start root hb prep wt cut emit

/-- A program tracking the automaton forces the partition of every reachable SCC
to be discrete. -/
theorem componentOK_of_tracker (prog : Program A (walk δ start)) (hr : Reach δ start root) :
    componentOK δ root = true := by
  obtain ⟨b, hb, prep⟩ := stabilized δ start root prog hr
  have id_on (q : Q) (hq : q ∈ component δ root) : b q = q := by
    obtain ⟨⟨w, rfl⟩, back⟩ := (mem_component ..).1 hq
    obtain ⟨u, hu, hm⟩ := prep w.length
    have eq := hm w (le_refl _) (inside_of_return δ root back)
    rw [walk_append, hu] at eq
    exact eq.symm
  apply decide_eq_true
  intro p hp q hq hn
  by_contra h
  exact hn ((id_on _ hp).symm.trans ((hb p hp q hq h).trans (id_on _ hq)))

end Yang
