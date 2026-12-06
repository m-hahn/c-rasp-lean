import Yang.Positional.Chunks
import Mathlib.Data.Prod.Lex

namespace Yang.Positional
variable {Q A B : Type}

private def optionOrder (X : Type) [LinearOrder X] : LinearOrder (Option X) :=
  LinearOrder.lift' Option.toList (by intro a b h; cases a <;> cases b <;> simp_all)

private def pairOrder (X Y : Type) [LinearOrder X] [LinearOrder Y] : LinearOrder (X × Y) :=
  LinearOrder.lift' (toLex : X × Y ≃ _) toLex.injective

private theorem edges_map (bs : List B) : (edges bs).map Prod.snd = bs := by
  unfold edges
  induction bs <;> simp [encode, *]

private theorem coherent [DecidableEq B] (es : List (Edge B)) {o : Option B}
    (h : endBlock es = some o) : edges (es.map Prod.snd) = es ∧ (es.map Prod.snd).head? = o := by
  induction es generalizing o with
  | nil => exact ⟨rfl, Option.some.inj h⟩
  | cons e es ih =>
    change (if endBlock es = some e.1 then some (some e.2) else none) = some o at h
    split at h
    next ht =>
      obtain ⟨he, hp⟩ := ih ht
      refine ⟨?_, Option.some.inj h⟩
      change ((es.map Prod.snd).head?, e.2) :: edges (es.map Prod.snd) = e :: es
      rw [he, hp]
    next => contradiction

/-- Check the path constraint and the DFA's answer simultaneously. -/
def edgeMachine [DecidableEq B] (M : Automaton Q B) : Automaton (Option (Option B × Q)) (Edge B) where
  start := some (none, M.start)
  step state e := do
    let (prev, q) ← state
    if prev = e.1 then some (some e.2, M.step q e.2) else none
  final state := state.elim false (fun s => M.final s.2)

private theorem edge_walk [DecidableEq B] (M : Automaton Q B) (es : List (Edge B)) :
    walk (edgeMachine M).step (edgeMachine M).start es =
      (endBlock es).map (fun b => (b, walk M.step M.start (es.map Prod.snd))) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [walk, ih]
    change _ = (if endBlock es = some e.1 then some (some e.2) else none).map _
    cases h : endBlock es with
    | none => rfl
    | some o => by_cases he : o=e.1 <;> simp [edgeMachine, he, walk]

/-- The product with the previous block generally has many inaccessible states.
Enumerate just the reachable ones before invoking the ordinary checker. -/
private def trim [Fintype Q] [DecidableEq Q] [Fintype B] (M : Automaton Q B) :
    Automaton (↥(reachable M.step M.start)) B where
  start := ⟨M.start, (mem_reachable ..).2 (reach_refl ..)⟩
  step q a := ⟨M.step q.val a, (mem_reachable ..).2
    (Reach.trans M.step ((mem_reachable ..).1 q.property) (reach_step ..))⟩
  final q := M.final q.val

private theorem trim_walk [Fintype Q] [DecidableEq Q] [Fintype B] (M : Automaton Q B)
    (w : List B) : (walk (trim M).step (trim M).start w).val = walk M.step M.start w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (fun q => M.step q a) ih

def checkEdges [Fintype Q] [LinearOrder Q] [Fintype B] [LinearOrder B] (M : Automaton Q B) : Bool :=
  letI := optionOrder B
  letI := pairOrder (Option B) Q
  letI := optionOrder (Option B × Q)
  letI := pairOrder (Option B) B
  (trim (edgeMachine M)).decideCRASP

theorem checkEdges_correct [Fintype Q] [LinearOrder Q] [Fintype B] [LinearOrder B] (M : Automaton Q B) :
    checkEdges M = true ↔ OnEdges (fun bs => M.final (walk M.step M.start bs)) := by
  classical
  letI := optionOrder B
  letI := pairOrder (Option B) Q
  letI := optionOrder (Option B × Q)
  letI := pairOrder (Option B) B
  change (trim (edgeMachine M)).decideCRASP = true ↔ _
  rw [Automaton.decideCRASP_program]
  change Program _ (fun es => (edgeMachine M).final (walk (trim (edgeMachine M)).step _ es).val) ↔ _
  simp only [trim_walk]
  constructor
  · intro p
    refine ⟨_, Plain.of_program p, ?_⟩
    intro bs
    dsimp only
    rw [edge_walk, end_edges, edges_map]
    rfl
  · rintro ⟨g, pg, hg⟩
    apply Plain.program
    apply (plain_end.combine pg (fun x b => x.isSome && b)).congr
    intro es
    rw [edge_walk]
    cases he : endBlock es with
    | none => rfl
    | some o =>
      simpa [edgeMachine, (coherent es he).1] using hg (es.map Prod.snd)

def blockMachine (M : Automaton Q A) (d : ℕ) (t : List A) : Automaton Q (Chunk A d) where
  start := M.start
  step q b := walk M.step q b.val
  final q := M.final (walk M.step q t)

private theorem block_walk (M : Automaton Q A) (d : ℕ) (t : List A) (bs : List (Chunk A d)) :
    walk (blockMachine M d t).step M.start bs = walk M.step M.start (bs.flatMap Subtype.val) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [walk, List.flatMap_cons, walk_append, blockMachine] at *; rw [ih]

end Yang.Positional

namespace Yang.Automaton
open Positional
variable {Q A : Type} [Fintype Q] [LinearOrder Q] [Fintype A] [LinearOrder A]

/-- Membership test. Its only numerical parameter is computed from the input DFA. -/
def decidePositional (M : Automaton Q A) : Bool :=
  let d := blockSize M.step
  decide (∀ t : Tail A d, checkEdges (blockMachine M d t.val) = true)

end Yang.Automaton

namespace Yang.Positional
variable {Q A : Type} [Fintype Q] [LinearOrder Q] [Fintype A] [LinearOrder A]

theorem decidePositional_normal (M : Automaton Q A) :
    M.decidePositional = true ↔ Enriched (fun w => M.final (walk M.step M.start w)) := by
  classical
  let d := blockSize M.step
  have hd : 0 < d := (blockSize_spec M.step).1
  change decide (∀ t : Tail A d, checkEdges (blockMachine M d t.val) = true) = true ↔ _
  simp only [decide_eq_true_eq, checkEdges_correct]
  have lang (t : Tail A d) (bs : List (Chunk A d)) :
      (blockMachine M d t.val).final (walk (blockMachine M d t.val).step (blockMachine M d t.val).start bs) =
        M.final (walk M.step M.start (t.val ++ bs.flatMap Subtype.val)) := by
    change M.final (walk M.step _ _) = _
    rw [walk_append, ← block_walk M d t.val]
    rfl
  simp only [lang]
  constructor
  · exact of_chunk_tests (A := A) hd (fun w => M.final (walk M.step M.start w))
  · rintro ⟨C, inst, tag, g, ⟨k, p, hp, loc⟩, pg, eq⟩ t
    let n := (k+1)*p
    let m := n*d
    have hn : 0 < n := Nat.mul_pos (by omega) hp
    have hk : k ≤ m := by
      have h₁ : k+1 ≤ n := Nat.le_mul_of_pos_right _ hp
      have h₂ : n ≤ m := Nat.le_mul_of_pos_right _ hd
      omega
    have div : p ∣ m := dvd_mul_of_dvd_left (dvd_mul_left ..) d
    have sets : actions M.step d = actions M.step m := by
      simpa [m, Nat.sub_add_cancel hn] using actions_multiple M.step (n-1)
    have expand (b : Chunk A d) : ∃ v : List A, v.length = m ∧ ∀ q, walk M.step q v = walk M.step q b.val := by
      apply (mem_actions ..).1
      rw [← sets]
      exact (mem_actions ..).2 ⟨b.val, b.property, fun _ => rfl⟩
    choose h len action using expand
    obtain ⟨F, pF, hF⟩ := long_blocks loc pg h len hk div t.val
    refine ⟨F, pF, fun bs => (hF bs).trans ((eq _).trans ?_)⟩
    have same : walk M.step M.start (bs.flatMap h) = walk M.step M.start (bs.flatMap Subtype.val) := by
      induction bs <;> simp [walk_append, action, *]
    dsimp only
    simp only [walk_append, same]

end Yang.Positional
