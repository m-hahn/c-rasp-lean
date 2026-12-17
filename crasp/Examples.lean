import CRASP

namespace CRASP.Examples

/-- The same letter test is read at the last real position or at EOS. -/
def lastTrue : Program Bool := ⟨.token true, false⟩
def atEOS : Ordinary.Formula Bool := .atom true

#guard lastTrue.accepts [false, true]
#guard !lastTrue.accepts [true, false]
#guard !lastTrue.accepts []
#guard ({ lastTrue with empty := true } : Program Bool).accepts []
#guard !atEOS.accepts [false, true]
#guard !atEOS.accepts []

/-- Count occurrences of true, including the last real letter. -/
def seenTrue : Ordinary.Formula Bool :=
  .threshold Unit (fun _ => 1) (fun _ => .atom true) 1

def seenTrueLines : Lines Bool [.bit, .count, .count, .bit] :=
  .snoc (.snoc (.snoc (.snoc .nil (.token true)) (.count .here)) .one)
    (.le .here (.older .here))

#guard seenTrue.accepts [false, true]
#guard !seenTrue.accepts []
#guard seenTrueLines.accepts .here false [false, true]
#guard !(Program.ofLines seenTrueLines .here false).accepts [false, false]

end CRASP.Examples
