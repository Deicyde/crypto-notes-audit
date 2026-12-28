# Note 147 · Can the last choice of free bits fail?

**No.** The [paper][paper] and [Lean][free] use different distributions. Both leave a common choice of exactly $k$ bits for all gates in [Theorem 1.2][statement]. We also checked a deterministic route that keeps **more than a tenth of every original margin** throughout the chosen subcube, for the strict representations used in the proof.

## Why both distributions work

Write $N$ for the number of candidates and $L=\log_2(32m)$. A [share][margin] $y_{gi}$ is the absolute weight of bit $i$ divided by gate $g$'s distance from its threshold at the chosen input. The [bounds][shares] are $0\le y_{gi}\le1/(4L)$ and $\sum_i y_{gi}\le n/(4k)$. Write $Y_g$ for the sum of the chosen shares.

* The paper has $N\ge n/2+k$. This pays for integer rounding since $k\lceil n/(2k)\rceil\le n/2+k$. One uniform draw per part gives each bit selection probability at most $2k/n$. The parts are disjoint and the draws independent, so the expected product of $1+4Ly_{gi}$ over selected bits is at most $\exp(4L\,\mathbb E Y_g)\le e^{2L}$.
* Lean only promises $N\ge n/2$. It takes a uniform $k$-subset and invokes [sampling without replacement][comparison]. Here is a direct check. In the expansion of the product, the probability of including any specified $r$ bits is at most $(k/N)^r$, by multiplying the successive fractions $(k-j)/(N-j)$ for $0\le j<r$ when $r\le k$, and zero otherwise. All coefficients are nonnegative. Thus the expected product is at most $\prod_i(1+4Ly_{gi}k/N)\le e^{2L}$.

Since $1+z\ge2^z$ on $[0,1]$, either product reaches $2^{4L}$ whenever $Y_g\ge1$, **including equality**. The union of all bad events has probability at most $m(e^2/16)^L<1/32$. This needs no independence between gates. The formal selection lemma omits $S\subseteq C$ in its conclusion, but its final map sends each member of a subset of the candidate subtype to its underlying bit. The [caller][caller] needs only the common cardinality and share bounds.

## An independent way to choose the bits

The [count before rounding][count] and [degree bound][degree] give
$N\ge n-18(0.023n)-n/16-m\ge 0.52349n>13n/25$.
In the [sum estimate][sum], keep the [geometric bound][geo] $7/2$ in place of $15/4$. The same witnesses then give $\sum_i y_{gi}\le7n/(30k)$, so $k\sum_i y_{gi}/N\le35/78$.

Start with $x_i=k/N$ for every candidate and preserve $\sum_i x_i=k$ in the unit box. Use the single potential

$$
F(x)=\sum_{g=1}^m\prod_i(1+4Ly_{gi}x_i)\le m\exp(4L\cdot35/78)
\quad\text{at the start}.
$$

Move two fractional entries by opposite amounts until one hits zero or one. Along this segment each product is a concave quadratic or affine function, since the varying factors have opposite slopes and the others are nonnegative. At least one endpoint does not increase $F$. Choose that endpoint. The integral sum precludes a single remaining fractional entry, so this ends at a set of exactly $k$ bits.

Finally $2^{4LY_g}\le F(x)$ for every gate at the endpoint. Since $\ln 2>2(1/3+1/81)=56/81$ by the positive series for $2\operatorname{arctanh}(1/3)$,

$$
Y_g\le\frac14-\frac5{4L}+\frac{35}{78\ln2}
<\frac{187}{208}-\frac5{4L}<0.9.
$$

Even if every changed bit moves the weighted sum in the unfavorable direction, the gate retains more than a tenth of its initial distance from the threshold. This verifies the [sign step][sign] without a concentration theorem. It uses the candidate construction and does not give an efficient way to find the original input.

## Exact arithmetic check

[Python](sample.py) uses $m=2$, $k=36$, $n=7{,}200{,}001$, and $3{,}840{,}000$ candidates. Neither required division is exact. On disjoint supports of $1{,}120{,}000$ candidates each, the shares are $1/24$ and $2/49$, respectively, and zero elsewhere. At the all-zero input one can realize these with unit negative weights and threshold $24$ for the first gate, unit positive weights and threshold $49/2$ for the second. Give the first gate an extra weight $49/2$ outside the candidate set so it is nonconstant. Both gates are strict. This tests the selection hypotheses without assuming these candidates were produced by the preceding allocation.

A bad sample needs 24 hits in the first support or 25 in the second. These events are disjoint. Exact counting gives different probabilities under the two laws, both below $1/32$. The rounding check starts with one representative per block of identical columns and the same fractional linear sums. It ends with shares $11/24$ and $20/49$. Run `python3 -I -B sample.py | diff -u sample.log -` to reproduce the [transcript](sample.log). The general argument is a written proof. No Lean build was used for this check.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/proof.tex#L111-L127
[free]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/FreeBits.lean#L16-L41
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Statements.lean#L42-L47
[margin]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Margins.lean#L28-L38
[shares]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Candidates.lean#L60-L70
[comparison]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Concentration/WithoutReplacement.lean#L70-L103
[caller]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube.lean#L27-L43
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Candidates.lean#L91-L126
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Parameters.lean#L123-L133
[sum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Parameters.lean#L158-L169
[geo]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Parameters.lean#L97-L112
[sign]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Margins.lean#L45-L52
