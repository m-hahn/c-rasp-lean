# Length generalization and communication complexity in Lean

This Lean 4 project follows the active [corrected manuscript](../../rasp-l/corrected/main_arxiv_noComments.tex). Import `Huang` to use the formalization.

| Result | Lean declaration | Proof status |
| --- | --- | --- |
| Theorem 7, length generalization | [`Huang.paperTheorem7` and `Huang.theorem7`](Huang/Theorem7.lean) | Proved with model-specific margin certificates and independently charged parameter and attention precision. |
| Theorem 7 with prescribed margins | [`Huang.theorem7_fixed`](Huang/Theorem7.lean) | Proved when the target witness and learning problem share the same margin constants and the precisions are independent. |
| Theorem 9, C-RASP to Limit Transformers | [`Huang.theorem9`](Huang/Theorem9.lean) | Proved for every word over the program's input alphabet, including the empty word, with the NoPE clause and uniform margins. |
| Theorem 12, one-way communication | [`Huang.theorem12`](Huang/Theorem12.lean) | Proved for each fixed matrix transformer with periodic positional encodings, local relative scores, and the attention and decision margins. |

## Theorem 7

At stage $n$, inference fits the target on every word of length at most $n$, at every allowed offset in a window of width $3n$. The selected model's regularizer is within $1/n$ of the infimum over consistent models. The theorem characterizes the tasks for which a run exists, every run has bounded cost, and every run eventually agrees with the target through length $2n$ at all allowed offsets. [Inference](Huang/Inference.lean)

**Margins and precision.** Each candidate declares parameter precision $p_{\rm param}$, attention precision $p_{\rm att}$, an attention margin $\eta$ in attention grid steps, and a decision margin $c/m^k$ at input length $m$. Writing $\mathcal R_0$ for the structural terms of the matrix regularizer, the training objective is

$$
\mathcal R(T)=\mathcal R_0(T)+p_{\rm param}+p_{\rm att}+1/\eta+1/c+k.
$$

`Certified.regularizer_eq` proves this identity for the objective used by inference. The target witness supplies its own margins. Its implementations on all finite windows inherit those margins at the same certificate cost. In the converse direction, an integer budget $B$ yields common valid margins $\eta=c=1/(B+4)$ and $k=B+1$ for every model in a bounded run. The reverse translation can raise parameter precision to store a product exactly while retaining the original attention rounding. [Margin costs and uniform bounds](Huang/MarginCost.lean) · [Matrix regularizer](Huang/HypothesisClass.lean) · [Reverse translation](Huang/WindowToLimit.lean)

**Limit to finite windows.** Two routing layers recover position relative to SOS at every offset. The first copies the phase of SOS to every query. The second selects the relative residue and writes its positional embedding into the original residual stream. A banded matrix on one-hot window positions implements each local relative score with ordinary attention. Its Euclidean operator norm is bounded by the sum of the absolute lag entries, independently of window width. The proof checks the position-product invariance, the regularizer, the causal attention scores, the Heaviside gates, and the output margins. [Routing semantics](Huang/RoutingExecution.lean) · [Routing invariance](Huang/RoutingInvariant.lean) · [Uniform-cost window construction](Huang/LagWitness.lean)

**Finite windows to limit descriptions.** Restricting near-minimal models to earlier windows gives one cutoff for their raw positional scores. Bounded-rank products on the dyadic grid give one period on the test windows. The reverse translation stores the raw lag table at $4p_{\rm param}$, copies $p_{\rm att}$, and preserves outputs and margins through the test window. A bounded-rank value matrix has only boundedly many nonzero rows because those rows must be nonzero in some basis column, and each dyadic basis column has bounded support. Restricting the residual stream to active coordinates and encoding the resulting matrices gives one finite table type for the entire run. Finite identification then proves eventual generalization. [Locality](Huang/Locality.lean) · [Periodicity](Huang/ProductPeriod.lean) · [Test-window simulation](Huang/WindowReplay.lean) · [Support bound](Huang/Sparse.lean) · [Reverse translation](Huang/WindowToLimit.lean)

## Theorem 9

The input alphabet embeds into the transformer alphabet, which contains distinct accept and reject symbols. At offset zero the transformer's last prediction equals the C-RASP decision for every word. The program supplies the empty-word decision. The Lean source language supports both Boolean and signed count registers. Its straight-line syntax permits references to earlier lines, and expanding those references preserves the value at every position. [Source syntax](../crasp/CRASP/Syntax.lean) · [Semantics](../crasp/CRASP/Semantics.lean) · [Straight-line programs](../crasp/CRASP/Lines.lean) · [Theorem statement](Huang/Theorem9.lean)

At word position $i\geq 1$, a count $C$ occupies a coordinate with value $C/(i+1)$. Uniform attention on the SOS indicator supplies $1/(i+1)$. A comparison tests $(2(C_2-C_1)+1)/(i+1)$, which accepts equality and stays at least $1/(i+1)$ from zero. For a local relation the compiler shifts the operand bit once per unit of lag and sums the normalized contributions from the allowed lags. The lag-one head reads its predecessor exactly and reads SOS at the left boundary. This uses one head per layer and can take extra layers for larger lags. [Count and comparison compilation](Huang/CRASPCompile.lean) · [Attention proof](Huang/CRASPHeads.lean)

The construction uses integer parameters. Lean verifies an attention margin of half a grid step and a decision margin of $1/(4m)$ at physical length $m$, including SOS. Programs using neither periodic predicates nor local counting relations compile with zero positional embeddings and zero relative attention scores. [Matrix construction and NoPE proof](Huang/CRASPTransformer.lean) · [Margins and whole-word evaluation](Huang/CRASPWord.lean)

## Theorem 12

For each fixed transformer, Lean constructs a deterministic one-way protocol with a message of type `BitVec (C * Nat.log2 N)`. The input has length $2N$ including SOS. Alice sees its first $N$ symbols. The decoder takes her message, Bob's own suffix, and a suffix position, and returns the symbol produced by the ordinary transformer evaluator at that position. At $N=1$, Alice's entire input is the publicly known SOS token and her message has zero bits. [Communication theorem](Huang/Theorem12.lean) · [Connection to the whole-word evaluator](Huang/Split.lean)

The proof sends the count and a quantized **mean** of the exact prefix values in each key group. Group sizes reconstruct each head's denominator, and group means are bounded independently of input length. A fixed grid for prefix keys suffices by the attention rounding margin. Bob reads polynomially accurate estimates of his keys, queries, and values. The decision margins preserve Heaviside outcomes and the winning output symbol. This proof works with exact normalized weights in the model and in Bob's reconstruction. [Protocol encoding](Huang/Protocol.lean) · [Grouped attention](Huang/Attention.lean) · [Score margins](Huang/Scores.lean)

The evaluator uses zero-based positions, nearest dyadic rounding with upward ties, a zero output for a zero attention denominator, and the least maximizing symbol in the alphabet order. [Matrix semantics](Huang/Model.lean) · [Margin definitions](Huang/Margins.lean)

## Build

The toolchain and mathlib are pinned to Lean 4.19.0. Lake builds the [shared C-RASP library](../crasp/) from the sibling directory `../crasp`. From this directory, fetch the mathlib build cache on a fresh checkout and build the default target.

```sh
lake exe cache get
lake build
```

To check the proof dependencies of Theorems 7 and 9 in Lean, run

```sh
lake env lean --stdin <<'LEAN'
import Huang
#print axioms Huang.paperTheorem7
#print axioms Huang.theorem9
LEAN
```
