# Note 72 · The half-unit in modular rounding

**The modulus condition leaves room for the floor in the encoding of one.** The [paper][paper] takes the least prime $Q>4Nw+2$. [Lean][mod] searches for the least prime at least $4Nw+3$, the same requirement on integers. The [statement][claim] gives zero error for every $n$.

The [cancellation argument][cancel] leaves one entry of the form $\lfloor Q/2\rfloor b-r$ with $|r|\le Nw$. For $b=0$ the distance to a multiple of $Q$ is at most $Nw<Q/4$. For $b=1$ it is at least $\lfloor Q/2\rfloor-Nw\ge Q/2-1/2-Nw>Q/4$. The last strict inequality is exactly where the additional two in $4Nw+2$ enter. The [decoder lemma][round] uses this distance in both directions.

At $n=1$, $N=1$, $w=8$, $Q=37$ and the second block is empty. The largest distance for zero is 8 and the smallest for one is 10. At $n=2$ both blocks are nonempty. The check enumerates every integer in the allowed residual interval for both bits, including endpoints, for both dimensions. It tests the final rounding rule. The [support proof][law] connects that rule to every honest key and encryption draw.

Run `python3 -B check.py` here for the [independent check](check.py) and compare the [output](check.log). This review covers honest correctness only. We read the source without rebuilding the upstream project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000072-pke-from-worst-case-equivalence/tex/scheme.tex#L2-L17
[mod]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000072-pke-from-worst-case-equivalence/lean/WorstCaseEquivalence/Definitions.lean#L101-L104
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000072-pke-from-worst-case-equivalence/lean/WorstCaseEquivalence/Statements.lean#L16
[cancel]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000072-pke-from-worst-case-equivalence/lean/WorstCaseEquivalence/Scheme/Correctness.lean#L73-L89
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000072-pke-from-worst-case-equivalence/lean/WorstCaseEquivalence/Scheme/Correctness.lean#L54-L71
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000072-pke-from-worst-case-equivalence/lean/WorstCaseEquivalence/Scheme/Correctness.lean#L94-L110
