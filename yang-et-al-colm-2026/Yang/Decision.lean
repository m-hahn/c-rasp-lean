import Yang.Pumping
import Yang.Construction

namespace Yang

variable {Q A : Type} [Fintype Q] [LinearOrder Q] [Fintype A] [LinearOrder A]

/-- State-tracking version of the decision procedure. -/
def decideTracking (δ : Q → A → Q) (start : Q) : Bool :=
  decide (∀ q ∈ reachable δ start, componentOK δ q = true)

theorem decideTracking_correct (δ : Q → A → Q) (start : Q) :
    decideTracking δ start = true ↔ Program A (walk δ start) := by
  simp only [decideTracking, decide_eq_true_eq, mem_reachable]
  exact ⟨global_tracker δ start, fun prog root => componentOK_of_tracker δ start root prog⟩

/-- A DFA, with an ordinary left-to-right word interface. -/
structure Automaton (Q A : Type) where
  step : Q → A → Q
  start : Q
  final : Q → Bool

namespace Automaton
variable (M : Automaton Q A)

def accepts (w : List A) : Bool := M.final (w.foldl M.step M.start)

def pairStep (pq : Q × Q) (a : A) := (M.step pq.1 a, M.step pq.2 a)

omit [Fintype Q] [LinearOrder Q] [Fintype A] [LinearOrder A] in
private theorem pair_walk (p q : Q) (w : List A) :
    walk M.pairStep (p, q) w = (walk M.step p w, walk M.step q w) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [walk, ih, pairStep]

/-- Two states have the same residual language exactly when their synchronized
product cannot reach states with different final bits. -/
def equivalent (p q : Q) : Bool :=
  decide (∀ t ∈ reachable M.pairStep (p, q), M.final t.1 = M.final t.2)

omit [LinearOrder A] in
private theorem equivalent_iff (p q : Q) :
    M.equivalent p q = true ↔ ∀ v, M.final (walk M.step p v) = M.final (walk M.step q v) := by
  simp only [equivalent, decide_eq_true_eq, mem_reachable, Reach]
  constructor
  · intro h w
    exact h _ ⟨w, M.pair_walk ..⟩
  · rintro h _ ⟨v, rfl⟩
    simpa [pair_walk] using h v

def rep (p : Q) : Q := ((enum Q).find? (M.equivalent p)).getD p

omit [LinearOrder A] in
private theorem found (p : Q) : ∃ r, (enum Q).find? (M.equivalent p) = some r := by
  cases h : (enum Q).find? (M.equivalent p) with
  | some r => exact ⟨r, rfl⟩
  | none =>
    have := (List.find?_eq_none.mp h) p (mem_enum _)
    simp [(M.equivalent_iff p p).2 (by simp)] at this

omit [LinearOrder A] in
private theorem rep_equiv (p : Q) : M.equivalent p (M.rep p) = true := by
  obtain ⟨r, hr⟩ := M.found p
  simpa [rep, hr] using List.find?_some hr

omit [LinearOrder A] in
private theorem rep_eq {p q : Q} (h : M.equivalent p q = true) : M.rep p = M.rep q := by
  have he : M.equivalent p = M.equivalent q := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [equivalent_iff]
    simp only [(M.equivalent_iff ..).1 h]
  obtain ⟨r, hr⟩ := M.found q
  simp [rep, he, hr]

def minimalStep (p : Q) (a : A) : Q := M.rep (M.step p a)

omit [LinearOrder A] in
private theorem rep_walk (p : Q) (w : List A) :
    walk M.minimalStep (M.rep p) w = M.rep (walk M.step p w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [walk, ih, minimalStep]
    apply M.rep_eq
    apply (M.equivalent_iff ..).2
    intro v
    have := (M.equivalent_iff ..).1 (M.rep_equiv (walk M.step p w)) (v ++ [a])
    simpa only [walk_append, walk] using this.symm

omit [LinearOrder A] in
private theorem track_of_language
    (prog : Program A (fun w => M.final (walk M.step M.start w))) :
    Program A (walk M.minimalStep (M.rep M.start)) := by
  classical
  let diff (pq : Q × Q) (w : List A) :=
    M.final (walk M.step pq.1 w) ≠ M.final (walk M.step pq.2 w)
  let suffix (pq : Q × Q) := if h : ∃ w, diff pq w then h.choose else []
  let obs (p : Q) (i : Q × Q) := M.final (walk M.step p (suffix i))
  have separatesRep (p q : Q) (h : obs p = obs q) : M.rep p = M.rep q := by
    apply M.rep_eq
    apply (M.equivalent_iff ..).2
    intro w
    by_contra hn
    have hx : ∃ w, diff (p, q) w := ⟨w, hn⟩
    have eq := congrFun h (p, q)
    simp only [obs, suffix, dif_pos hx] at eq
    exact hx.choose_spec eq
  let decode (t : Q × Q → Bool) := if h : ∃ q, obs q = t then M.rep h.choose else M.start
  have signals (i : Q × Q) : Program A (fun w => obs (walk M.step M.start w) i) := by
    apply (prog.future (suffix i)).congr
    simp [obs, walk_append]
  apply ((Program.table false signals).map decode).congr
  intro w
  rw [rep_walk]
  let q := walk M.step M.start w
  have h : ∃ r, obs r = obs q := ⟨q, rfl⟩
  change decode (obs q) = M.rep q
  rw [show decode (obs q) = _ from dif_pos h]
  exact separatesRep _ _ h.choose_spec

/-- Decide C-RASP membership from any finite DFA. Canonicalizing residual states
first makes the result independent of inaccessible states and redundant copies. -/
def decideCRASP : Bool :=
  let canonical := tabulate M.rep
  decideTracking (fun q a => canonical.get (M.step q a)) (canonical.get M.start)

theorem decideCRASP_program :
    M.decideCRASP = true ↔ Program A (fun w => M.final (walk M.step M.start w)) := by
  simp only [decideCRASP, get_tabulate]
  change decideTracking M.minimalStep (M.rep M.start) = true ↔ _
  rw [decideTracking_correct]
  refine ⟨fun p => (p.map M.final).congr ?_, M.track_of_language⟩
  intro w
  rw [rep_walk]
  exact ((M.equivalent_iff ..).1 (M.rep_equiv _) []).symm

end Automaton
end Yang
