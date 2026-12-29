# Note 71 · Repetitions with a common prime and matrix

**The majority bound holds after conditioning on the shared choices.** The [paper][paper] fixes a prime and matrix once for all repetitions. Each round sends an eight-bit bin and interprets it at its midpoint. The [Lean vote][vote] uses the same midpoint and the half-open interval $[1/4,3/4)$. It adds one half to the bin number before division by 256.

The [printed second moment estimate][moment] uses $0.015$ and a tail threshold $127/512$. The [formal proof][round] uses a slightly looser estimate. Its upper bound on the single-round error simplifies to

$$
(512/127)^2\big((1.02\cdot0.12)^2+0.0003\big)
=\frac{1564852224}{6300390625}<\frac14.
$$

This estimate alone gives about $0.2484$, above the paper’s intermediate $0.244$. The [final claim][claim] requires only the exponent $1/8$. For each fixed prime and matrix, the [product distributions][scheme] give independent votes. A failure entails at least half of the votes being wrong. The tie goes to zero, so an exact tie can contribute to failure only when the message is one. Hoeffding’s inequality gives the exponent $2(1/2-1/4)^2=1/8$. The [last proof][proof] takes expectations over the common choices after applying that bound. It requires no unconditional independence.

The check verifies both rational estimates, all 256 bin centers at zero offset, and every possible vote count through 256 repetitions.

Run `python3 -B check.py` here for the [independent check](check.py) and compare the [output](check.log). This review covers honest correctness only. We read the source without rebuilding the upstream project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000071-pke-from-sublinear-gap-bdd/tex/scheme.tex#L5-L19
[vote]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000071-pke-from-sublinear-gap-bdd/lean/LatticeGap/Definitions/Scheme.lean#L51-L60
[moment]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000071-pke-from-sublinear-gap-bdd/tex/scheme.tex#L24-L37
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000071-pke-from-sublinear-gap-bdd/lean/LatticeGap/Scheme/Correct.lean#L126-L160
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000071-pke-from-sublinear-gap-bdd/lean/LatticeGap/Statements.lean#L41-L42
[scheme]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000071-pke-from-sublinear-gap-bdd/lean/LatticeGap/Definitions/Scheme.lean#L83-L90
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000071-pke-from-sublinear-gap-bdd/lean/LatticeGap/Scheme/Correct.lean#L162-L174
