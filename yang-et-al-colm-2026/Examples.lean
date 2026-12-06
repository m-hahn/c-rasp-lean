import Yang

open Yang

namespace Yang.Examples

/-- Figure 1 uses the alphabet a (false), b (true). The final catch-all case
is the rejecting sink. This DFA accepts (ab + bbaa)*. -/
def abOrBbaa : Automaton (Fin 6) Bool where
  start := 0
  final q := q == 0
  step q b := match q.val, b with
    | 0, false => 1
    | 1, true  => 0
    | 0, true  => 2
    | 2, true  => 3
    | 3, false => 4
    | 4, false => 0
    | _, _     => 5

/-- The other DFA in Figure 1 accepts (ab + aabb)*. -/
def abOrAabb : Automaton (Fin 5) Bool where
  start := 0
  final q := q == 0
  step q b := match q.val, b with
    | 0, false => 1
    | 1, true  => 0
    | 1, false => 2
    | 2, true  => 3
    | 3, true  => 0
    | _, _     => 4

#guard abOrBbaa.decideCRASP
#guard !abOrAabb.decideCRASP

def parity : Automaton Bool Unit := ⟨fun q _ => !q, false, id⟩
#guard !parity.decideCRASP

/- Both parity states now accept, so minimizing yields the universal language. -/
#guard ({ parity with final := fun _ => true } : Automaton Bool Unit).decideCRASP

/-- Huang programs read the last letter at the final real position. -/
def endsInB : Automaton Bool Bool := ⟨fun _ a => a, false, id⟩
#guard !endsInB.decideCRASP

#guard parity.decidePositional
#guard endsInB.decidePositional

/-- Count b modulo two over a binary alphabet. -/
def parityOfB : Automaton Bool Bool := ⟨fun q b => xor q b, false, id⟩
#guard !parityOfB.decidePositional

/-- The state stores the two most recent letters, padded with a at the start. -/
def penultimateB : Automaton (Bool ×ₗ Bool) Bool where
  start := toLex (false, false)
  step q b := toLex ((ofLex q).2, b)
  final q := (ofLex q).1
#guard penultimateB.decidePositional

/-- The language Σ* b e*, where a and b overwrite the state and e preserves it. -/
def lastNonNeutralB : Automaton Bool (Fin 3) where
  start := false
  step q a := if a = 0 then false else if a = 1 then true else q
  final := id
#guard !lastNonNeutralB.decidePositional

end Yang.Examples
