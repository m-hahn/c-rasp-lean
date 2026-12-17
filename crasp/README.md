# C-RASP in Lean

The [Huang transformer compiler](../huang-et-al-iclr-2025/) and the [Yang DFA procedures](../yang-et-al-colm-2026/) both use this Lake package. Each paper project builds independently with `../crasp` present. The library itself depends only on mathlib and its dependencies.

Use `import CRASP` for both variants. Both accept ordinary left-to-right lists, but they read their answers at different positions.

| Type | Readout | Modules |
| --- | --- | --- |
| `CRASP.Program A` | Last real letter, with a separate Boolean for the empty word | [Syntax](CRASP/Syntax.lean), [semantics](CRASP/Semantics.lean), [count bounds](CRASP/Bounds.lean), [straight-line programs](CRASP/Lines.lean) |
| `CRASP.Ordinary.Formula A` | A fresh EOS position, including on the empty word | [Formulas](CRASP/Formula.lean), [counter programs](CRASP/Counter.lean) |

`CRASP.Program.ofLines_accepts` proves that expanding a sequence of instructions preserves its decision. `CRASP.Ordinary.Formula.program_iff_formula` relates ordinary formulas to strict-prefix counter programs. The counter representation stores words newest letter first.

The paper imports retain the names `Huang.CRASP.Program`, `Yang.Formula` and `Yang.Program` for existing proofs. New code can import the modules above directly.

## Build and run

With Lean and mathlib pinned to v4.19.0, run these commands from this directory.

```sh
lake exe cache get
lake build
lake env lean Examples.lean
```
