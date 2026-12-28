# Note 176 · What does the exponential line count measure?

**The stated lower bounds survive.** Allowing any number of terms with nonnegative real weights in one counted LS or LS₊ step does not evade the proof. In fact, the pinned node theorem implies **more than 4ⁿ counted linear lines** for every instance of [ManyLinearLines](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Statements.lean#L30-L42). The published [expansion argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Proofs/LinearLines.lean#L203-L222) gives 2ⁿ/O(n).

The distinction between the two counts in [§3.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/tex/model.tex#L34-L48) matters on the very same formulas. In LS_bc the exact minimum number of lines affine in their own contexts grows only linearly for fixed degree and address length. The exponential cost in such a proof can be localized to the expansion of **one** Sum into earlier products. Below, n is the number of edges, including loops. The formula is [liftedTseitin](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/Formula.lean#L19-L56), with its crossing-edge clauses.

## Exactly which axioms must appear?

Take a connected graph with at least two vertices and odd total charge. Put R = 2ᵗ. Write dᵤ for the number of edges crossing the singleton u, and cᵤ for the number of connected components after deleting u. Keep parallel edges distinct. The exact minimum number of affine lines in an [LS_bc refutation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/BranchAndCut.lean#L29-L71) is

$$
1 + A, \qquad A = \sum_u (2R)^{d_u} 2^{d_u-c_u}.
$$

A clause at u fixes an address, a pointer bit and the addressed table entry on each crossing edge. These data fix its hidden edge bits z. The clause can be the **only** false clause of a complete assignment precisely when, for each component C of G−u,

$$
\sum_{e\text{ from }u\text{ to }C} z_e = \sum_{v\in C}\operatorname{charge}(v) \pmod 2.
$$

Necessity follows by summing the vertex constraints in C. Conversely, set the internal edges outside a spanning tree of C to zero and solve the tree from the leaves up. The displayed parity ensures the root equation. Every resulting bit can be lifted to a pointer and a table, preserving the chosen local data. Odd total charge forces the remaining violation at u. A violated vertex falsifies just its [matching clause](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Proofs/Formula.lean#L47-L78).

The conditions involve disjoint nonempty bundles of edges, giving 2^(dᵤ−cᵤ) local bit patterns and 2R choices of pointer and addressed value per bit. Thus A counts exactly the clauses with single-violation witnesses. Each such witness identifies the vertex and its local data uniquely, so the count has no duplicates. Fix one justification per proof line. Omitting any such axiom leaves its witness satisfying all the cited axioms. By soundness it then satisfies each derived line whenever it extends that line's context, which precludes the contradiction. All axiom lines are affine. The empty-context contradiction is an additional affine line, since each clause has a satisfying assignment.

**Why these clauses suffice.** For any complete assignment the set T of violated vertices has odd size. Choose a spanning tree and take a leaf u of its smallest subtree containing T, or the sole member if T is a singleton. This leaf belongs to T. All other violations lie in one component of G−u when there are any. Every component therefore has evenly many violations. Summing the equations with these errors shows that the false clause at u meets all the displayed conditions.

Use just these A clauses, with empty contexts. For every joint choice of addresses, pointer bits and addressed entries on all r nonloop edges, form the subcube indicator I as a product of literals. These (4R)ʳ subcubes partition the cube, including the unused table entries and loop variables. Choose a mandatory clause false on the subcube. One Product multiplying its slack by I gives −I. This function is nonlinear since it fixes r(t+2) ≥ 2 distinct bits and has a nonzero mixed difference on two of them. One Sum gives −1. This attains A+1 affine lines, with exponentially many additional lines counted by Theorem 1.1.

## Where the large cost is unavoidable

Assume the full [Setting](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/Formula.lean#L46-L56) and odd charge. Suppose a refutation has at most 4ⁿ affine lines. For each affine Sum expand all intermediate nonlinear Sums, stopping at earlier affine lines and nonlinear Products. Collect repeated terms and restrict the resulting functions to the points where the conclusion fails **in its context**.

**For at least one such Sum, even a minimum-support nonnegative combination of those functions giving the required slack uses more than 4ⁿ terms.** Otherwise retain one node per affine line, as in the [paper's conversion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/tex/model.tex#L77-L84). Contexts are rectangles. Extend the row and column parts of each affine slack so it never fails outside its context. Axioms give leaves and Cut and Branch give unions. Both Branch premises are affine in their own contexts by restriction. Each retained Product uses one term. In an expanded Sum the factors of every contributing Product serve the conclusion by transitivity. Literal indicators split into a row part and a column part. A nonnegative coefficient can be absorbed into the row part. These are [legal summands](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Nodes.lean#L61-L90), including a single earlier affine slack by taking the other factors equal to one.

Equality is required only on failure points, so any of the proposed shorter combinations would do. This would give at most 4ⁿ nodes, each using at most 4ⁿ summands, ending in a node failing everywhere. The [node theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/NodeTheorem.lean#L62-L81) excludes exactly this. The expansion can pass through many intermediate Sums, so this conclusion imposes no immediate fan-in requirement.

In a representation with the fewest nonzero coefficients, the function vectors on the failure set are linearly independent. Given a nonzero dependence d, change its sign if necessary so some dᵢ > 0. From the positive weights c subtract d times the least cᵢ/dᵢ over those indices. This preserves the represented function, keeps all weights nonnegative and removes at least one term.

## Dimension and the full parameter range

The number of cube bits is M = n(t+1+2ᵗ). Even when t is arbitrarily large compared with n, there is a useful dichotomy.

* The [expansion condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs/MultigraphDefs.lean#L63-L68) gives connectivity. With v vertices we have hv ≥ 10⁸d, v ≥ 10⁸ and n ≥ v−1. Some dᵤ ≥ 3, since otherwise the connected graph with loops removed would be a path or cycle, with a contiguous floor(v/2)-vertex set having at most two boundary edges. This contradicts h floor(v/2) ≥ hv/3. If 2n ≤ 3(t+1), that vertex supplies at least 2^(3(t+1)) ≥ 4ⁿ mandatory clauses. Counting the final contradiction as well already rules out a proof with at most 4ⁿ affine lines.
* Otherwise t+1 < 2n/3. The degree-at-most-two space on the cube has dimension at most (M+1)² ≤ (2n·2^(2n/3))² < 2^(3n/2), using 2n < 2^(n/12) for n ≥ 128. Restriction to any subset cannot increase this dimension.

In the [counted LS and LS₊ model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/BranchAndCut.lean#L96-L116), every term has degree at most two. The same node argument applies directly to each lift, with literal bounds represented by nodes having no failures. Every square and every permitted product is itself a legal node summand. Thus the required independent family cannot exist. This proves the stronger 4ⁿ lower bound, including the large-address case by the mandatory-axiom argument. [Refutation.ofPlus](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Proofs/LinearLines.lean#L147-L157) also transfers it to counting syntactically linear lines in ordinary LS₊ proofs.

For LS_bc put D = max(2, floor(n/(2(t+1)))). When D > 2 put z = 2^(−2(t+1)). Multilinear monomials span all degree-at-most-D functions on the cube. Their count is bounded by

$$
\sum_{i=0}^D {M\choose i} \le z^{-D}(1+z)^M
 \le 2^n \exp(n/2^{t+1}) < 2^{3n/2},
$$

since M ≤ n·2^(t+1) and t ≥ 1. For D = 2 the preceding quadratic estimate applies. Hence **more than 4ⁿ − 2^(3n/2) distinct Product lines** in that one expansion have degree above D on the conclusion's context. Each needs at least D−3 distinct still-free variables in its literal factors, since two affine factors and one affine square contribute at most four degrees. For fixed t this is a linear lower bound on the number of such variables per product for sufficiently large n.

## Checks and limits

[cores.py](cores.py) enumerates every connected labelled simple graph on 2–5 vertices, every odd charge and every edge assignment, plus two multigraphs. It compares the parity characterization to the actual single-violation witnesses and checks coverage of all assignments. On four lifted examples it independently evaluates the signed bits of the indicator products, checks nonlinearity and verifies the final sum on all 28,672 points. It also tests 3,473 dimension comparisons. These small graphs test the identities only. They do not meet Setting.

[Compression.lean](Compression.lean) checks the elimination of one dependent term over an arbitrary ordered field, given a positive pivot minimizing the ratio. The choice of pivot, graph argument, dimension estimates and application of the pinned node theorem above are written proofs. No rebuild of Note 176 is claimed. Run with Python 3.10+ and Lean 4.34.1 in a matching Mathlib environment.

```sh
python3 -B cores.py | diff -u cores.log -
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false Compression.lean | diff -u Compression.log -
```
