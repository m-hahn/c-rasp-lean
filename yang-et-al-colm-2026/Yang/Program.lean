import CRASP.Counter

namespace Yang

export CRASP.Ordinary (total Program)

namespace Program
export CRASP.Ordinary.Program
  (const extend map congr pair combine test equals table next future select filter
   ever ever_definable firstEvent first_definable)
end Program

variable {A B : Type}

/-- Run a DFA on an internally reversed word. -/
def walk (step : B → A → B) (start : B) : List A → B
  | [] => start
  | a :: w => step (walk step start w) a

theorem walk_append (step : B → A → B) (start : B) (v w : List A) :
    walk step start (v ++ w) = walk step (walk step start w) v := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [walk, ih]

theorem walk_reverse (step : B → A → B) (start : B) (w : List A) :
    walk step start w.reverse = w.foldl step start := by
  induction w generalizing start with
  | nil => rfl
  | cons a w ih => simp [walk_append, walk, ih]

end Yang
