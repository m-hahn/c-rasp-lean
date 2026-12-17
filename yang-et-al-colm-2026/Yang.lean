import CRASP.Legacy
import Yang.Decision
import Yang.Formula
import Yang.Positional.Compile

namespace Yang.Automaton

variable {Q A : Type} [Fintype Q] [LinearOrder Q] [Fintype A] [LinearOrder A]

/-- The C-RASP ∩ REG decision theorem. The input may be any finite DFA. On the
right is the inclusive-count syntax evaluated at EOS on every left-to-right word. -/
theorem decideCRASP_correct (M : Automaton Q A) :
    M.decideCRASP = true ↔ ∃ φ : Formula A, ∀ w : List A, φ.accepts w = M.accepts w := by
  rw [M.decideCRASP_program, Formula.program_iff_formula]
  constructor
  · rintro ⟨φ, h⟩
    exact ⟨φ, fun w => by simpa [Formula.accepts, accepts, walk_reverse] using h w.reverse⟩
  · rintro ⟨φ, h⟩
    refine ⟨φ, fun w => ?_⟩
    simpa only [Formula.accepts, accepts, List.reverse_reverse, ← walk_reverse] using h w.reverse

/-- A computable Lean decision for existence of an equivalent formula. -/
def decidableDefinability (M : Automaton Q A) :
    Decidable (∃ φ : Formula A, ∀ w : List A, φ.accepts w = M.accepts w) :=
  decidable_of_iff (M.decideCRASP = true) M.decideCRASP_correct

end Yang.Automaton
