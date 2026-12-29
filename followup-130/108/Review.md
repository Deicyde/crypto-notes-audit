# Note 108 · Which components count toward the cubic budget?

**The rigid-set summary and Theorem 1.2 charge singletons differently. The proof of Theorem 1.2 uses the less restrictive condition stated in the paper.** The [paper][paper] bounds the sum of cubes of the sizes of nontrivial components. Lean [defines those components][def] to have at least two points. The separate [GluingHelps statement][both] sums over every set, even one-point sets.

Take 64 labeled points in the cyclic group of order 64. Require the second point to equal the first plus one and leave all other points free. There is one component of size two and 62 singletons. The graph is acyclic and the two prescribed offsets in its only nontrivial component are distinct. Theorem 1.2 charges $2^3=8$, exactly $64/8$. The rigid-set summary would charge $8+62=70$.

For the [random translation interpretation][throw], after placing the first pair, the 62 other labeled points have $62!$ ways to fill the remaining positions. All placements have the same probability. Thus

$$
P_{\rm rigid}=\frac{62!}{64^{62}},\qquad
P_{\rm loose}=\frac{64!}{64^{64}},\qquad
\frac{P_{\rm rigid}}{P_{\rm loose}}=\frac{64}{63}.
$$

This is a genuine extra case for the numbered theorem. The [rigid-set proof][summary] uses the full sum to bound a smaller sum. The [numbered proof][main] goes directly to [Glued.mirror][mirror], which already omits singletons. It never needs the stronger hypothesis.

The standalone check verifies the component budgets and the exact count comparison by clearing denominators. The assignment of probabilities follows from the counting argument above.

Run `lean +leanprover/lean4:v4.34.1 Check.lean` here for the [standalone check](Check.lean) and compare the [axiom reports](Check.log). This check concerns only the combinatorial statement above. We read the source without rebuilding the upstream project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000108-short-proof-mirror-theorem/tex/intro.tex#L27-L31
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000108-short-proof-mirror-theorem/lean/MirrorTheory/Definitions.lean#L49-L54
[both]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000108-short-proof-mirror-theorem/lean/MirrorTheory/Statements.lean#L18-L28
[throw]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000108-short-proof-mirror-theorem/tex/idea.tex#L7-L14
[summary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000108-short-proof-mirror-theorem/lean/MirrorTheory/Systems/GluingHelps.lean#L60-L76
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000108-short-proof-mirror-theorem/lean/MirrorTheory/Systems/MirrorTheorem.lean#L19-L23
[mirror]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000108-short-proof-mirror-theorem/lean/MirrorTheory/Systems/GluingHelps.lean#L39-L42
