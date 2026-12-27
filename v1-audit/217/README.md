# Note 217 · Moving a plane can destroy uniqueness

**Theorem 1.1 survives.** A plane can move off the cube vertices while keeping every edge it strictly sliced. Requiring each edge to stay sliced exactly once is stronger and can fail even when every plane is essential. The [main proof][transfer] requires only the first property. The checks below include a standalone Lean proof and a finite Python test. We did not rebuild the upstream development.

## A cube where removing all ties forces overlaps

Let $R(x,y)=(1-y,x)$ and $f(x,y)=x-2y$. Take the four forms $f(R^j(x,y))$ for $0\le j<4$ and the fifth form $2z-1$. Use their zero sets in three-dimensional space.

On each horizontal square, $f$ vanishes at $(0,0)$ and strictly cuts just the edge from $(1,0)$ to $(1,1)$. The rotations take successive edges. The fifth plane cuts the four vertical edges. **All twelve edges are cut exactly once, yet the product of the five forms vanishes at every vertex.**

Any replacement that avoids all vertices and keeps each plane's original cuts must add at least eight plane–edge incidences. Any assignment of signs to the corners of a square changes sign an even number of times around it. Each of the first four planes must therefore add a cut on each of two squares. The [checker](ties.py) tries all 256 ways to assign signs to the eight zeros while retaining the other signs. It finds [8 to 12 additional incidences](ties.log).

The minimum is attained. Replace each form $L$ by $2L+1$. This moves the zeros to the positive side, preserves every other sign and yields exactly 20 cuts counted with multiplicity. The [standalone Lean proof](Square.lean) checks the original configuration, proves the lower bound of 20 for **every** assignment of nonzero signs preserving the original cuts, and checks this extremal example. The lower bound allows changes even to signs that were originally nonzero.

The [paper's parity argument][idea] for $m\ge n$ uses a product with **no** vertex zeros. The section assumes that all planes miss the vertices before it considers uniqueness. This example defeats an attempt to shift an arbitrary exact cover and retain that uniqueness. It satisfies $m\ge n$ itself. The [Lean warm-up][once] states its no-zero assumption explicitly and is separate from Theorem 1.1.

## The weaker warm-up extends to ties

Here is an independent argument for the [bound of $2m$][introexample] when each edge is cut at most once. Let $t$ be the minimum number of forms vanishing at a vertex. Choose a minimizing vertex and let $Q$ be the product after omitting those $t$ factors. It is nonzero there. Wherever $Q$ is nonzero, every omitted factor must vanish by minimality.

For a sliced edge $uv$, either $Q$ vanishes at an endpoint or the unique slicing factor is retained and changes sign. Thus $Q(u)Q(v)\le0$, so $Q(u)^2+Q(v)^2\le(Q(u)-Q(v))^2$. Write $s(v)$ for the number of incident sliced edges. Since $\deg Q\le m-t$, counting undirected edges once and applying the [paper's influence inequality][influence] gives

$$
\sum_v s(v)Q(v)^2
\le \sum_{uv\text{ edge}}(Q(u)-Q(v))^2
\le 2(m-t)\sum_v Q(v)^2.
$$

The factor two comes from counting each edge twice in the paper. Some vertex therefore has $s(v)\le 2(m-t)$. For a full cover this gives $m\ge n/2+t$. This estimate alone does not give $m\ge n$ in general.

## What the main proof needs

* **Edges.** The [paper][paper] and [Lean][definitions] both use strictly opposite signs. Directions count once regardless of multiplicity. [The geometric translation][geometry] identifies a bit flip with Hamming distance one and the sign test with strict opposite sides. Zero normals contribute no cuts. Removing them and duplicate planes leaves the minimum unchanged.
* **Quantifiers and constants.** [Part (a)][statement] allows even an empty family. [Perturbing][nudge] can only enlarge the set of sliced directions. A vertex good for the shifted family thus works for the original. The [weighted estimate][estimate] gives $48\cdot64/63<49$. With $A=\lceil\log_2(64m)\rceil$, the bound is $49mA$ for $m\ge1$. For a full cover and $n\ge3$, [part (b)][transfer] uses $A\le\lceil\log_2 n\rceil$ if $64m\le n$, and $n<64m\le98m$ otherwise.
* **Exponent.** The [attained minimum][limit] for $n\ge3$ lies between $n/(49\lceil\log_2 n\rceil)$ and $\lceil5n/6\rceil$. Its logarithm base $n$ tends to one. This leaves the logarithmic gap open. [Finding 75][index] concerns the [sum of random exponents][olddegree]. That sum can exceed the actual degree but the proof needs only an upper bound.
* **Parity.** The shift [preserves the Boolean threshold test][threshold], including equality. For $n\ge4$, [restricting both values of one bit][square] doubles the number of functions on the remaining $n-1$ bits. This yields $(n-1)/(98\lceil\log_2 n\rceil)$ dependencies per bit even with direct inputs to the output gate. [Summing these][wires] gives the claimed wire bound.

## Reproduction

Run the following commands in this directory to compare the [Lean axiom report](Square.log) and [Python output](ties.log). The general argument for the weaker bound is a written proof.

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 Square.lean | diff -u Square.log -
python3 -B ties.py | diff -u ties.log -
~~~

[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing.lean#L58-L95
[idea]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/idea.tex#L3-L14
[once]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing/SlicedOnce.lean#L3-L28
[introexample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/README.md#L15-L21
[influence]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L5-L12
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/intro.tex#L7-L23
[definitions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Definitions.lean#L20-L47
[geometry]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Geometry.lean#L28-L85
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Statements.lean#L11-L42
[nudge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Background/Hyperplanes.lean#L99-L108
[estimate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing.lean#L22-L54
[limit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/SlicingNumber.lean#L11-L55
[index]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/FINDINGS.md#L87
[olddegree]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/proof-scope/Influence.md#L9-L15
[threshold]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Parity/Threshold.lean#L54-L65
[square]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Parity.lean#L35-L80
[wires]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Parity/GatesAndWires.lean#L84-L105
