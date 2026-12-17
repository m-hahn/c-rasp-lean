# Deciding C-RASP membership for regular languages

This Lean 4 project proves that an executable Boolean test on a finite DFA accepts exactly when some C-RASP formula recognizes the DFA's language. It follows the automata approach in Appendix J of [Yang et al., *Algebraic Decomposition Theory for Transformer Length Generalization*](https://arxiv.org/abs/2608.13433).

The main theorem is in [Yang.lean](Yang.lean).

```lean
theorem decideCRASP_correct (M : Automaton Q A) :
    M.decideCRASP = true ↔ ∃ φ : CRASP.Ordinary.Formula A, ∀ w : List A, φ.accepts w = M.accepts w
```

The state and alphabet types are finite and linearly ordered for enumeration. The input can contain unreachable states and multiple states with identical residual languages. Words at the public interface are ordinary left-to-right lists. Formulas use letter predicates, Boolean connectives and integer-weighted thresholds on inclusive prefix counts. They read their answer at a fresh EOS position, including on the empty word.

## C-RASP[periodic, local]

A second procedure decides whether a finite DFA has an equivalent program in Huang et al.’s sense. A program may use arbitrary periodic unary predicates, finite sets of causal lags, unrestricted inclusive counts, integer arithmetic, and conditionals. It reads its output at the last real position. The Lean program carries a separate Boolean for the empty word. [Huang et al., Definition 8](https://arxiv.org/html/2410.02140v2#S4.SS2) · [Lean program semantics](../crasp/CRASP/Semantics.lean)

```lean
theorem decidePositional_correct (M : Automaton Q A) :
    M.decidePositional = true ↔
      ∃ p : CRASP.Program A, ∀ w, p.accepts w = M.accepts w
```

With `import Yang`, use `#eval M.decidePositional` to run the test. The input is just the DFA. The period and lookback of a prospective program need no user-supplied bound. [Executable test](Yang/Positional/Decision.lean) · [Correctness theorem](Yang/Positional/Compile.lean)

The reduction proceeds in three steps.

1. For each length `n`, compute the set of state transformations induced by all words of that length. Choose the first positive `d` for which lengths `d` and `2d` induce the same set. Finiteness guarantees such a length, and the set then agrees at every positive multiple of `d`. [Stable.lean](Yang/Positional/Stable.lean)
2. Split the input into complete `d`-letter blocks and a final fragment. For each possible fragment, run the ordinary C-RASP checker on a DFA whose input symbols record the previous and current block. The DFA checks adjacent blocks for consistency and evaluates the original DFA with the fragment appended. A periodic predicate and a lookback of `2d` positions let a Huang program recover this encoding. [Chunks.lean](Yang/Positional/Chunks.lean) · [Decision.lean](Yang/Positional/Decision.lean)
3. For completeness, normalize a Huang program to an ordinary prefix-counting program on letters annotated with a finite window and a periodic phase. Choose a multiple of `d` that covers the window and is divisible by the period. Every original block has a replacement of this length with the same action on every DFA state. Its annotated letters now depend only on the previous and current block, which lets the ordinary checker simulate the program. [HuangSemantics.lean](Yang/Positional/HuangSemantics.lean) · [BlockCode.lean](Yang/Positional/BlockCode.lean) · [Compile.lean](Yang/Positional/Compile.lean)

This implementation enumerates the `|Σ|^d` possible blocks. For example, take an `n`-state cycle over two letters, both of which advance one state. Then every length `k` induces rotation by `k`, so the least positive stable length is `d = n`. The block alphabet already has `2^n` symbols. The proof establishes decidability. Whether a different positional procedure has polynomial running time is a separate question.

## Build and run

The project pins Lean and mathlib to v4.19.0. Lake builds the [shared C-RASP library](../crasp/) from the sibling directory `../crasp`. The Huang project is independent of this build. With elan installed, run the following in this directory.

```sh
lake exe cache get
lake build
lake env lean Examples.lean
```

[Examples.lean](Examples.lean) checks the Figure 1 pair. The procedure accepts `(ab + bbaa)*` and rejects `(ab + aabb)*`. It also checks unary parity, a redundant DFA for the universal language, and the language of words ending in a specified letter. The positional checker accepts unary length parity, words ending in `b`, and words with penultimate letter `b`. It rejects parity of the number of `b`s over a binary alphabet and the language `Σ* b e*` over `{a, b, e}`, where `e` is neutral.

## Proof for ordinary C-RASP

1. [Decision.lean](Yang/Decision.lean) computes residual equivalence by synchronous product reachability. It proves that language recognition is equivalent to tracking the reachable states of the resulting minimal machine.
2. [Refinement.lean](Yang/Refinement.lean) refines pairs of states within each strongly connected component. An integer potential can separate a pair if its increments agree on internal transitions with the same letter and previously indistinguishable sources. [Finite.lean](Yang/Finite.lean) solves these homogeneous equations by fraction-free elimination and proves that its columns detect every possible separation.
3. [Construction.lean](Yang/Construction.lean) builds a global state-tracking program from the computed local trackers. It records the first exit from each component and starts the downstream tracker on the remaining letters.
4. [Pumping.lean](Yang/Pumping.lean) proves the converse by induction on counter instructions. For each finite continuation length it chooses a prefix after which the program output depends only on the final partition class. A counter with zero drift on all loops induces a state potential. A nonzero drift allows pumping far enough to keep its threshold test constant on the chosen continuations.
5. [Formula.lean](../crasp/CRASP/Formula.lean) proves equivalence between the [counter programs](../crasp/CRASP/Counter.lean) and the inclusive-count C-RASP formula syntax. This supplies the formula witness in the main theorem.

The formal result covers termination and correctness. A polynomial bit-time proof for ordinary C-RASP would also need to bound the integer sizes and the work of evaluating the nested linear maps in the elimination routine. The present elimination theorem proves the kernel property used by the checker.
