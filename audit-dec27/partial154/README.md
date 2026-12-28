# Note 154 · Does matching every binary price suffice?

**The paper and the Lean statement agree.** [Theorem 1.1][paper] concerns the whole perfect matching polytope. The [Lean statement][statement] uses [equality with an affine image][definition] of the feasible positive semidefinite matrices. The [polytope][poly] is the convex hull of perfect matching indicators. Thus a formulation must contain every such indicator. Merely reporting the right infimum for every zero-one edge price need not supply these points, as the [earlier examples](../lifts154/README.md) demonstrate.

We checked whether this distinction survives closer inspection of the proof. [Theorem 5.3(b)][odd] allows more general output sets, but it still needs the perfect matchings themselves. [Lemma 5.2][factor] needs actual feasible points for the columns. A query making one matching free can give nearly zero total weight elsewhere while putting arbitrarily large weight on its free edges. Directly substituting this point into the odd cuts does not recover the required entries. These hypotheses are present in the source. This comparison adds no defect to the audit.

## What follows without bounds on free coordinates

Fix one semidefinite formulation on the edges of the complete graph. Suppose that for every set of edges the infimum of its total weight equals the minimum number of those edges in a perfect matching. We use only distinct-vertex coordinates. The source uses all unordered pairs, so one can project away loops for these prices or insert zeroes where a full vector is required.

The strongest result here is an [exponential lower bound with local symmetry](triples.md). Partition all but a small fraction of the vertices into disjoint triples. In each triple assume that two generating swaps can be carried out by orthogonal conjugations on the feasible matrices, relabeling the outputs accordingly. The conjugations can be chosen separately. Then the order of the formulation grows exponentially in the number of vertices. It suffices to check nonnegativity, certain star and odd-cut inequalities and one carefully chosen near-optimal output. This works even without attainment. The required symmetry on the lifted matrices is an extra assumption.

The key is to make a **partial matching** free. We can subtract the expense of covering its exposed vertices with a sum of nonnegative terms depending on at most two row bits apiece. This leaves exactly the required count on every cut that crosses no free pair. The calculation works even on other cuts, where the formula keeps the free crossing weight explicitly. The [proof with triples](triples.md) combines this identity with a local parity construction and the [paper's functional on edge assignments][pe].

| Further check | What it establishes |
| --- | --- |
| [Supports of square roots](fourier.md) | Without symmetry, a small factorization would require some entry of a row square root to have exponentially many Fourier coefficients. This does not bound the matrix order on its own. |
| [Permutations within larger blocks](symmetric.md) | Independent even permutations in each sufficiently large constant block also give an exponential bound. This version assumes a representation on the lift. |
| [Encoding odd cuts by exposed vertices](markers.md) | A proposed reduction using one common free graph and sets of marker vertices would need exponentially many distinct markers, even if additional unmarked vertices are unlimited. |
| [Convex families of skew matrices](skew.md) | A separate certificate scheme on disjoint six-vertex blocks needs exponentially many families, with matching exponential rate. This obstruction uses a uniform lower bound on the least singular value within each family. |

**Still open in this comparison.** We have no unconditional order bound of this kind for arbitrary lifts with unrestricted outputs and only the binary price requirement. None of the four restrictions in the table is asserted as a necessary property of general semidefinite formulations.

## Replay and limits

The [replay script](replay.sh) uses the pinned source and the [previous bundler](../lifts154/bundle.py). It rebuilds eleven source files through the factorization lemma as one module with unchanged proof bodies, then rechecks the [previous nine reports](../lifts154/expected.log). The five files below add 25 reports. The script compares them to [expected.log](expected.log) and appends the [finite calculations](finite.log) to the [fresh run](verified.log). The four shared dependencies are prebuilt. Lean 4.34.1 via Elan and Python 3.10 or later suffice.

```sh
SOURCE=/absolute/path/to/crypto-notes
AUDIT=/absolute/path/to/crypto-notes-audit
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build Shared.Algebra.Graphs.MultigraphDefs Shared.Complexity.Definitions.PolyTime \
  Shared.Probability.Fourier.Definitions Shared.LinearAlgebra.Definitions.Spectral
lake env sh "$AUDIT/audit-dec27/partial154/replay.sh" "$SOURCE"
```

* [Residual.lean](Residual.lean) checks paid-degree nonnegativity, the incidence count and the correction formula for arbitrary finite edge and vertex types.
* [Factor.lean](Factor.lean) invokes the actual factorization lemma on valid affine slacks and feasible outputs under explicit hypotheses. It bounds the order after adding the correction and proves that the remainder vanishes on cuts crossing no free pair.
* [Ports.lean](Ports.lean) characterizes the three-port construction and arbitrary chains, including the exact gate count.
* [Orbit.lean](Orbit.lean) proves the dimension bound for commuting involutions given a nonzero initial vector and sign-switching maps. It also checks the sufficient condition using evaluation at rows.
* [Signs.lean](Signs.lean) verifies the determinant sign obstruction and the product and covering counts given consistent signs.

[finite.py](finite.py) tests every assignment on three small even-degree multigraphs, all 764 partial matchings against all 256 rows on eight vertices, all 512 block signings and 10,626 rational mixtures. It uses exact arithmetic and includes crossing cuts with very large free weights. The small graphs test the construction independently of expansion. The full asymptotic deductions, symmetry and separation arguments, functional, assignment of ports across the graph, marker LP and singular-value arguments are **written proofs**. This replay does not rebuild the complete rank theorem.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/intro.tex#L12-L18
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Statements.lean#L18-L38
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Definitions.lean#L26-L51
[poly]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Definitions.lean#L54-L71
[odd]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L26-L38
[factor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Formulations/Factorization.lean#L67-L102
[pe]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L67-L79
