# Length generalization and communication complexity in Lean

This Lean 4 project follows the active [corrected manuscript](../../rasp-l/corrected/main_arxiv_noComments.tex). Import `Huang` to use the formalization.

| Result | Lean declaration | Proof status |
| --- | --- | --- |
| Theorem 7, length generalization | [`Huang.theorem7`](Huang/Theorem7.lean) | Proved with model-specific margin certificates and independently charged parameter and attention precision. |
| Theorem 7 with prescribed margins | [`Huang.theorem7_fixed`](Huang/Theorem7.lean) | Proved when the target witness and learning problem share the same margin constants and the precisions are independent. |
| Theorem 12, one-way communication | [`Huang.theorem12`](Huang/Theorem12.lean) | Proved for each fixed matrix transformer with periodic positional encodings, local relative scores, and the attention and decision margins. |

## Theorem 7

At stage $n$, inference fits the target on every word of length at most $n$, at every allowed offset in a window of width $3n$. The selected model's regularizer is within $1/n$ of the infimum over consistent models. The theorem characterizes the tasks for which a run exists, every run has bounded cost, and every run eventually agrees with the target through length $2n$ at all allowed offsets. [Inference](Huang/Inference.lean)

**Margins and precision.** A model declares an attention margin $\eta$ measured in attention grid steps and a decision margin $c/m^k$ at input length $m$. In `theorem7`, the target witness may choose its own constants. Training compares models across all such choices and charges $1/\eta+1/c+k$ in addition to the matrix regularizer. The objective charges $p_{\rm param}$ and $p_{\rm att}$ once each. If total cost is bounded by an integer $B$, then $\eta=c=1/(B+4)$ and $k=B+1$ work simultaneously for the entire run. The two precisions can vary from model to model. [Margin costs and uniform bounds](Huang/MarginCost.lean) · [Precision and rounding](Huang/Precision.lean) · [Matrix regularizer](Huang/HypothesisClass.lean)

The corrected manuscript flags two gaps in its literal statement. It fixes the learning problem's margins while allowing the target witness to supply its own, and ties parameter precision to attention precision. For example, four factors of $1/2$ produce $1/16$, which needs four fractional bits for storage. Changing the attention grid from one fractional bit to four then changes the rounded score from zero to $1/16$. The Lean theorems use the independent-precision convention. The literal shared-precision claim is recorded separately as `PaperTheorem7` and remains conditional. [Manuscript margin note](../../rasp-l/corrected/main_arxiv_noComments.tex#L693) · [Manuscript precision note](../../rasp-l/corrected/main_arxiv_noComments.tex#L3924) · [Checked arithmetic example and literal statement](Huang/WindowTranslations.lean)

**Limit to finite windows.** Two routing layers recover position relative to SOS at every offset. The first copies the phase of SOS to every query. The second selects the relative residue and writes its positional embedding into the original residual stream. A banded matrix on one-hot window positions implements each local relative score with ordinary attention. Its Euclidean operator norm is bounded by the sum of the absolute lag entries, independently of window width. The proof checks the position-product invariance, the regularizer, the causal attention scores, the Heaviside gates, and the output margins. [Routing semantics](Huang/RoutingExecution.lean) · [Routing invariance](Huang/RoutingInvariant.lean) · [Uniform-cost window construction](Huang/LagWitness.lean)

**Finite windows to limit descriptions.** Restricting near-minimal models to earlier windows gives one cutoff for their raw positional scores. Bounded-rank products on the dyadic grid give one period on the test windows. The reverse translation stores the raw lag table at $4p_{\rm param}$, copies $p_{\rm att}$, and preserves outputs and margins through the test window. A bounded-rank value matrix has only boundedly many nonzero rows because those rows must be nonzero in some basis column, and each dyadic basis column has bounded support. Restricting the residual stream to active coordinates and encoding the resulting matrices gives one finite table type for the entire run. Finite identification then proves eventual generalization. [Locality](Huang/Locality.lean) · [Periodicity](Huang/ProductPeriod.lean) · [Test-window simulation](Huang/WindowReplay.lean) · [Support bound](Huang/Sparse.lean) · [Reverse translation](Huang/WindowToLimit.lean)

## Theorem 12

For each fixed transformer, Lean constructs a deterministic one-way protocol with a message of type `BitVec (C * Nat.log2 N)`. The input has length $2N$ including SOS. Alice sees its first $N$ symbols. The decoder takes her message, Bob's own suffix, and a suffix position, and returns the symbol produced by the ordinary transformer evaluator at that position. At $N=1$, Alice's entire input is the publicly known SOS token and her message has zero bits. [Communication theorem](Huang/Theorem12.lean) · [Connection to the whole-word evaluator](Huang/Split.lean)

The proof sends the count and a quantized **mean** of the exact prefix values in each key group. Group sizes reconstruct each head's denominator, and group means are bounded independently of input length. A fixed grid for prefix keys suffices by the attention rounding margin. Bob reads polynomially accurate estimates of his keys, queries, and values. The decision margins preserve Heaviside outcomes and the winning output symbol. This proof works with exact normalized weights in the model and in Bob's reconstruction. [Protocol encoding](Huang/Protocol.lean) · [Grouped attention](Huang/Attention.lean) · [Score margins](Huang/Scores.lean)

The evaluator uses zero-based positions, nearest dyadic rounding with upward ties, a zero output for a zero attention denominator, and the least maximizing symbol in the alphabet order. [Matrix semantics](Huang/Model.lean) · [Margin definitions](Huang/Margins.lean)

## Build

The toolchain and mathlib are pinned to Lean 4.19.0. From this directory, fetch the mathlib build cache on a fresh checkout and build the default target.

```sh
lake exe cache get
lake build
```
