import Yang.Refinement

set_option linter.unusedSectionVars false

namespace Yang
variable {A Q : Type}

variable [Fintype Q] [LinearOrder Q] [Fintype A] [LinearOrder A] (δ : Q → A → Q)

private theorem downstream_smaller {p r : Q} (hr : Reach δ p r) (hn : ¬ Reach δ r p) :
    (reachable δ r).card < (reachable δ p).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun q hq => (mem_reachable ..).2 (Reach.trans δ hr ((mem_reachable ..).1 hq)), ?_⟩
  intro h
  apply hn
  apply (mem_reachable ..).1
  rw [h]
  exact (mem_reachable ..).2 (reach_refl ..)

/-- Glue the local programs at the first transition leaving each component. -/
theorem global_tracker (root : Q) (ok : ∀ r, Reach δ root r → componentOK δ r = true) :
    Program A (walk δ root) := by
  classical
  induction root using (measure (fun r => (reachable δ r).card)).wf.induction with
  | h root ih =>
    let W := component δ root
    obtain ⟨f, pf, hf⟩ := local_tracker δ root (ok _ (reach_refl ..))
    let event (q : Q) (a : A) := if δ q a ∈ W then none else some (δ q a)
    let exitAt := Program.firstEvent f event
    have pe : Program A exitAt := pf.first_definable event
    let tailWord := Program.select exitAt (fun e _ => e.isSome)
    have invariant (w : List A) :
        match exitAt w with
        | none => Inside δ W root w ∧ tailWord w = []
        | some r => (Reach δ root r ∧ ¬Reach δ r root) ∧ walk δ root w = walk δ r (tailWord w) := by
      induction w with
      | nil => exact ⟨root_mem .., rfl⟩
      | cons a w ihw =>
        have hx : exitAt (a :: w) = (exitAt w).or (event (f w) a) := rfl
        have ht : tailWord (a :: w) = if (exitAt w).isSome then a :: tailWord w else tailWord w := rfl
        rw [hx, ht]
        cases he : exitAt w with
        | some r =>
          rw [he] at ihw
          exact ⟨ihw.1, congrArg (fun q => δ q a) ihw.2⟩
        | none =>
          rw [he] at ihw
          simp only [Option.none_or, Option.isSome_none, Bool.false_eq_true, if_false]
          rw [hf w ihw.1]
          by_cases hm : δ (walk δ root w) a ∈ W
          · simpa [event, hm] using And.intro (show Inside δ W root (a::w) from ⟨ihw.1, hm⟩) ihw.2
          · have hr : Reach δ root (δ (walk δ root w) a) := ⟨a :: w, rfl⟩
            have hn : ¬Reach δ (δ (walk δ root w) a) root :=
              fun back => hm ((mem_component ..).2 ⟨hr, back⟩)
            simp [event, hm, hr, hn, ihw.2, walk]
    let tracker (r : Q) := if Reach δ root r ∧ ¬Reach δ r root then walk δ r else fun _ => root
    have sub (r : Q) : Program A (tracker r) := by
      dsimp only [tracker]
      split_ifs with h
      · exact ih r (downstream_smaller δ h.1 h.2) (fun q hq => ok q (Reach.trans δ h.1 hq))
      · exact .const root
    have pt := pe.filter (fun e _ => e.isSome) (Program.table root sub)
    apply (((pe.pair pf).pair pt).map (fun x => x.1.1.elim x.1.2 x.2)).congr
    intro w
    have hi := invariant w
    cases he : exitAt w with
    | none =>
      rw [he] at hi
      simpa only [he, Option.elim_none] using hf w hi.1
    | some r =>
      rw [he] at hi
      simpa only [he, Option.elim_some, tracker, if_pos hi.1] using hi.2.symm

end Yang
