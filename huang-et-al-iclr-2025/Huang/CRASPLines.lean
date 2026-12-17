import CRASP.Lines
import Huang.CRASP

/-! Original names for the straight-line syntax and its semantics. -/
namespace Huang.CRASP

export _root_.CRASP (Ref Instruction Lines)

namespace Ref
export _root_.CRASP.Ref (here older)
end Ref

namespace Instruction
export _root_.CRASP.Instruction
  (token truth position neg conj le one add sub cond count localCount expand eval NoPE)
end Instruction

namespace Lines
export _root_.CRASP.Lines (nil snoc expand eval eval_expand NoPE expand_noPE accepts)
end Lines

namespace Program
export _root_.CRASP.Program (ofLines ofLines_accepts)
end Program

end Huang.CRASP
