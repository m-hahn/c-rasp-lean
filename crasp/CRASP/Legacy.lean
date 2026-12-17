import CRASP.Semantics

/-! Both paper projects originally exposed the positional language as
`Huang.CRASP`. Keep those names available without importing either paper. -/
namespace Huang.CRASP

export _root_.CRASP (Unary lagsOf mem_lagsOf Kind Term Value Program letters)

namespace Unary
export _root_.CRASP.Unary (mk period test periodic)
end Unary

namespace Kind
export _root_.CRASP.Kind (bit count)
end Kind

namespace Term
export _root_.CRASP.Term
  (token truth position neg conj le one add sub cond count localCount
   eval eval_localCount eval_sos NoPE rename eval_rename noPE_rename)
end Term

namespace Program
export _root_.CRASP.Program (mk output empty accepts decision rename accepts_rename)
end Program

end Huang.CRASP
