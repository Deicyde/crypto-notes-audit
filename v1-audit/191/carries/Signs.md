# From a wrong guess to a wrong halting answer

**The signs matter at the level of Theorem 1.3.** The [printed example][remark] shows a false translation test if all separator signs are positive. It cannot itself give a false halting answer. The [actual construction][factors] and [Lean][lean] alternate the signs throughout.

In Remark 7.3 all three ratios are one, so every operation is a [zero test][rules]. The [Lean example][example] uses three tests of counter one for the matrix calculation. The last guess, 802, is even, so the corresponding graph edge needs a test of counter two instead. That substitution leaves the matrix unchanged. In fact there are four legal choices of the three tests. On the true input $n=0$ both counters stay at zero, so every such path ending at halt follows a genuine halting run.

## A four-operation test

On input $n=1$, with packed value $N=2$, use these guesses in the [graph][graph].

| Operation | $a$ | $b$ | $a$ modulo 6 |
|---|---:|---:|---:|
| Test counter two for zero | 2 | 5 | 2 |
| Test counter two for zero | 2,398,808 | 2,404,805 | 2 |
| Test counter one for zero | 6,005 | 5 | 5 |
| Decrement counter one | 2 | 1 | 2 |

Every edge is allowed. With positive separators the [carry equations][carry] hold with every $u_j=0$, $w=(18,0,-18,0)$ and $y=(0,-35{,}982,35{,}982,0,0)$, using $z=y$ for this variant. The [direct integer product][check] has translation $(12,0)$. Use the four available end loops to cancel the linear parts in reverse order. This takes 4,809,638 loops and leaves the translation unchanged. The vertex labels cancel along the path, giving the [exact target][target].

Make the four rows a chain ending at halt. Send all alternative branches to an infinite increment loop, except the decrement branch at row three. There, after decrementing, test counter one again. On zero loop forever. On a positive value decrement once more and enter the [paper's fixed machine][machine]. Input one takes the decrement at row three and loops. Inputs $n\ge2$ enter the fixed machine on $n-2$, so the halting set is still undecidable and both counters are zero on every genuine halt.

With the specified alternating signs the same guesses give translation $(18{,}422{,}853{,}085{,}440{,}012,46{,}056{,}988{,}785{,}600)$, far from the target. [Lemma 7.2][lemma] excludes every other incorrect guess. The [replay log](signs.log) checks both products and all cleanup loops by repeated squaring. Only the altered construction gives the false positive.

[remark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L115-L117
[factors]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L49-L60
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Carries.lean#L29-L52
[rules]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/machines.tex#L19-L29
[example]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/Examples.lean#L43-L55
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L119-L138
[carry]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L72-L84
[check]: signs.py
[target]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L165-L170
[machine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/machines.tex#L3-L17
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Carries.lean#L187-L205
