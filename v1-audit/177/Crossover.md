# Note 177 · When do the two proof lengths separate?

**At $w=138$ the published bounds themselves force a separation.** The [earlier check](../../audit-dec27/lines177/First.md) found that the lower bound for small coefficients first beats the *clause count* at $w=133$. Here we compare it with the [upper bound for the ordinary refutation][short] of the same formula. The latter comparison directly tests [Theorem 1.1][intro].

At 138, an ordinary proof has at most **37,078,961,363,385,969,682,384,832,133,132,665,902,100** lines with every coefficient and right side smaller than $2^{17695}$ in absolute value. Every two-premise semantic proof with coefficients below $2^{2944}$ in absolute value takes **more than $2^{135}$ lines**, even with unrestricted right sides. This is over $7/6$ of the ordinary upper bound. The [line map][line] puts the right side entirely in the column score. The [row count][lower] is independent of it.

## The same formula on both sides

Use the [standard game][game], $\ell=\lceil\log_2 w\rceil$, $k=8w\ell$, $n=k+1$, $L=320nw^2\ell$ and $N=1+(w+1)n$. The [word length][word] is $K=k+2+\lceil\log_2(w+3)\rceil$. Put $A=(1+wn)Ln$ and $S=(A+1)L$. The [input count][weight] is $W=S+nL$. The [gate type][gate] has two summands of size $S$ and one of size $A$, so $G=2S+A$. This retains the final choice in each maximum and minimum, matching the literal Lean formula.

The [volume][volume] is $V=(W+G+1)(K+1)$, and the formula has $v=12V$ variables, including unused bits. The [threshold fits][fits], so the ordinary refutation has at most $U=700V$ lines and numbers of absolute value below $2^{2K+11}$. Write $D=2^{w-3}$. The [integer check](crossover.py) gives $D<U$ for every $4\le w\le137$ and $7U<6D$ for $138\le w\le255$. From $w=256$ onward the [volume estimate][volbound] and [input estimate][mbound] give

$$
U\le10500 W(k+2)\le10500\,(16w\ell)^{10}\le10500\cdot16^{10}w^{20}.
$$

Seven times this last bound is below $6D$ at 256. At each further step the polynomial grows by a factor at most $(257/256)^{20}<2$ while $D$ doubles.

## Why the lower bound already applies

The [general upstream estimates][eventual] begin at 160. For **all** $w\ge138$ we can check [admissibility and the score budget][game] directly. We have $n\ge6w$, $k<n$ and $8nw\mid L$. Since $\ell\le w$, we have $n\le9w^2$, $N<20w^3$ and $L\le2880w^5$. Therefore

$$
4NL+4\le230404w^8\le w^{11}\le2^{11\ell}.
$$

The **natural** logarithm is at most $11\ell\ln 2<11\ell$, and $22\cdot11<320$. Also, $w\le2^w$, $4N+2\le128w^3$ and $\ell\ge8$, so

$$
w(4N+2)^w\le(256w^3)^w\le2^{4w\ell}=2^{k/2}.
$$

Thus $R\ge2^{k/2}$. Choose $B=2^{\lceil k/3\rceil}$. Since $v=12V<U<D$ and $w-3+\lceil k/3\rceil\le k/2$, we have $vB+1\le DB\le R$. The [semantic lower bound][lower] now gives strictly more than $D$ lines. [Ordinary rules][semantic] also satisfy the semantic condition.

Run `python3 -I -B crossover.py` and compare [the transcript](crossover.log). The script checks the integer comparisons and the base and growth estimates. The deduction for all larger sizes uses the written argument above. This locates the first separation of these two particular estimates. It does not locate the first separation of optimal proofs or construct an enormous proof file.

[short]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/ShortRefutation.lean#L68-L79
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/intro.tex#L12-L18
[line]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/SmallCoefficients.lean#L16-L35
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/SmallCoefficients.lean#L61-L83
[game]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L138-L153
[word]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Circuit.lean#L87-L94
[weight]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Formula.lean#L26-L39
[gate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Circuit.lean#L12-L38
[volume]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Formula/Size.lean#L62-L69
[fits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Circuit.lean#L183-L194
[volbound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Formula.lean#L50-L59
[mbound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L96-L104
[eventual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L54-L86
[semantic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CuttingPlanes/Basic.lean#L37-L48
