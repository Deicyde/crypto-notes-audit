# Note 215 · Is the covering radius actually attained?

**Yes. No loss in Theorem 7.1 or Corollary 7.2.** The [paper][paper] defines the covering radius as the *least* nonnegative scale whose integer translates cover the whole space. The [formal corollary][statement] asserts coverage at the particular scale $d/N$. That conclusion is equivalent to the paper’s statement, including existence of a least scale. It does not assert that $d/N$ itself is least.

## Why the translation works

Write $K$ for the sum of the segments $[0,b_i]$. It is compact, convex and contains zero. For each point $y$, the scales at which $y$ is covered form the projection onto the first coordinate of

$$
\{(r,x)\in\mathbb R\times K: y-rx\in\mathbb Z^d\}.
$$

This set is closed because the integer lattice is closed. The projection stays closed because $K$ is compact. Intersect over **all** $y$ and with $[0,\infty)$. If the resulting set contains $d/N$, it is nonempty, closed and bounded below, so its infimum belongs to it. Conversely, any least covering scale at most $d/N$ gives coverage at $d/N$ since $rK\subseteq tK$ for $0\le r\le t$. The case $t=0$ uses equality of the two scales.

The distinction between a least scale and a working scale is real. For $N=d=1$ and $b_1=2$, the interval $[0,2]$ first covers modulo the integers at scale $1/2$, strictly below $d/N=1$. This example uses translations by *all* integers. For translations by the generated lattice $2\mathbb Z$, the least scale is instead $1$. The [stronger lattice result][generated] still yields the ordinary upper bound by inclusion.

## Hypotheses and proof scope

* Theorem 7.1 explicitly assumes the integer vectors span. The [formal base polytope][defs] already encodes this. Any basis in its definition spans, and the convex hull of an empty set of indicators is empty. The [upstream proof][generated] also checks nonnegative weights and identifies the Minkowski sum with the coefficient intervals, including zero weights.
* Corollary 7.2 retains $1\le d\le N$ and linear independence over the reals on **each set of $d$ indices**. Repeated vectors count as distinct indices. The [formal proof][average] averages the $N$ cyclic shifts of one $d$-set instead of all $d$-sets. Each shift is a basis and each index belongs to exactly $d$ shifts counted with multiplicity. This works even when $d=N$. The proof chooses the initial set of indices using the size bounds alone.
* The [earlier graph review][graph] covers the distinct ordinary and strongly connected conclusions. The graph hypotheses in [Theorems 1.1, 1.3 and 1.4][intro] retain their force in [the formal statements][graphstatements]. For instance, the last theorem uses all odd cuts, without adding connectivity. The change of scale formulation checked here is confined to Section 7.

[Cover.lean](Cover.lean) proves the spanning implication, closedness of the lattice and admissible scales, the three properties of the Minkowski sum, and the exact equivalence with a least-scale statement under the original quantified hypotheses. The numerical example, review of the cyclic shifts and graph comparison are written arguments. The replay checks the copied definitions and corollary byte for byte against the pin in a separate namespace. It uses selected Mathlib imports and does not rebuild the upstream network proof.

## Replay

Use Lean 4.34.1 with the [pinned Mathlib revision](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lake-manifest.json#L4-L13). With its Lake dependencies built, run the following from this directory.

```sh
src=/absolute/path/to/crypto-notes
export LEAN_PATH="$(cd "$src/notes/000017-index-of-encryption-and-complexity-notes" && lake env printenv LEAN_PATH)"
sh replay.sh "$src"
```

The script compares the six axiom reports to [expected.log](expected.log) and treats warnings as errors. [verified.log](verified.log) records the second run.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/zonotopes.tex#L18-L43
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Statements.lean#L173-L191
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Definitions.lean#L134-L151
[generated]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Zonotopes.lean#L12-L39
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Zonotopes.lean#L40-L64
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intro.tex#L15-L67
[graphstatements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Statements.lean#L28-L93
[graph]: ../../v1-audit/215/README.md
