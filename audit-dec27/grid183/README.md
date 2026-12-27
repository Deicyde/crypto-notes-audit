# Note 183 · Which matrix product costs the most?

**The kept rows dominate the square-block charges throughout the paper’s interval.** [Finding 87](../../resource-counts/Grid.md#which-cost-dominates) correctly showed that the second of the [three displayed estimates][table] can be larger than the first. The table overestimates the number of batches enough to reverse their order. Even at the earlier example with $\delta=(1-10^{-30})/4$ and $\tau=9/4$, the kept product eventually outweighs the other two steps combined by a polynomial factor.

This compares the specific schedules in the paper and formal proof, charging $s^\tau$ per square of side $s$. It gives no lower bound on actual runtime, the cost of an optimized circuit, or arbitrary witnesses to [the existential statements][statements]. Both main theorems stand.

## Two estimates on the same grid

Fix a rational $0<\delta<1$, $\kappa=\delta/2$, $q=\lceil 2^{4/\delta}\rceil\ge17$, and $N$ vertices in a grid of size $G=q^m$ with $N\le G\le qN$. This covers [full padding][pad] and every embedding in the [Lean proof][restrict], where $m=\lfloor\log_q N\rfloor+1$ even at exact powers. Put

$$
\rho=\frac{2}{q^2-1},\qquad \sigma=\log_q\frac{2q}{2q-1}.
$$

**Labels.** Even counting empty labels, the [exact cardinality][labels] is

$$
(2q-1)^m(q^2m+1)2^m q^{\lfloor\kappa m\rfloor}
\le (q^2m+1)G^{1+\delta-\sigma}.
$$

Use $4\le q^\kappa$. The same upper bound follows from the [paper’s palette][palette] without the floor. The factor $(1-1/(2q))^m$ survives if we keep the logarithmic factor $O(m)$.

**Kept pairs.** For any such embedding, $|S|=\Omega(N^{2-\rho})$. To prove this, fix $d=\lfloor\rho m\rfloor+1$ prefix digits and $P=q^d$ possible prefixes. Summing squared prefix occupancies gives at least $N^2/P$ ordered pairs with the same prefix.

In the full grid there are $G^2/P$ pairs agreeing there. Under the uniform distribution on these pairs, squared distance $X$ is a sum of $m-d$ independent digit contributions with [one-digit mean][mean] $\mu=(q^2-1)/6$ and variance at most $q^4$. A [dropped pair][kept] has

$$
X-\mu(m-d)>\mu d-\kappa m/2 > m/12.
$$

Chebyshev thus bounds the number of dropped pairs sharing a prefix, even after restriction, by $144q^4G^2/(mP)$. For $m\ge288q^6$ this is at most $N^2/(2P)$. Hence $|S|\ge N^2/(2P)$, as claimed since $P\le qG^\rho$. Independence was used only on the full grid. The threshold is sufficient and very large.

**The key comparison is $\rho<\sigma$.** The inequality $\ln x\le x-1$ gives $\sigma\ge 1/(2q\ln q)$ and $\ln q=4\ln 2+\ln(q/16)\le 3+q/16$. For $q\ge17$, $4q(3+q/16)<q^2-1$.

## Following the integer block sizes

Take $K\ge2$, $t=\tau-2>\delta$. For [grouped inputs][group] put $N=n^j$, $H=n^r$, with fixed $j\ge1$ and $r\ge0$. The ordinary case has $j=1,r=0$. The [kept product][rows] has dimensions $R=|S|N^{K-2}$, $X=HN^K$, $Z=N^K$, with $1\le R\le Z\le X$.

The [paper][paperrows] takes $\lceil Z/R\rceil^2$ squares of side $R$ in the ordinary case, using the padded size for $N$. [Lean][blocks] adds one to each dimension, takes the shortest as $s=R+1$, and uses $\lfloor a/s\rfloor+1$ blocks on each enlarged side $a$. The number of blocks times $s^2$ lies between $(X+1)(Z+1)$ and $8(X+1)(Z+1)$. Both roundings therefore give charge

$$
\Theta(XZ R^t)=\Omega(HN^{K\tau-\rho t}).
$$

For the [batch products][batches] two dimensions are at most $Y=N^{K-1}$ and the third at most $X$. The same rounding bound gives $O(XY^{1+t})$ per label, including a constant number of products. The [cross-term matrices][cross] take $O(N^2Y^\tau)$ even over all pairs. The resulting upper bounds are

$$
O(mH N^{K\tau-(t-\delta+\sigma)}),\qquad O(N^{K\tau-t}).
$$

Both are polynomially smaller than the kept charge, since $t>\rho t$ and

$$
t-\delta+\sigma-\rho t=(t-\delta)(1-\rho)+(\sigma-\rho)+\rho(1-\delta)>0.
$$

Where [Lean substitutes schoolbook multiplication][blocks] for $\tau>3$, use effective $t=1$ in this schedule comparison. The [field proof][field] already budgets both terms and uses [a parameter][saves] $\delta\le\gamma/2$ for $\tau\ge2+\gamma$. The [time proof][time] takes $\gamma=\omega-2$ and $\tau=\omega+\varepsilon/(2K)$, and [Remark 5.2][school] takes $\delta=1/2$, $\tau=3$. None of them needs the table’s ordering or an exact kept fraction.

## Replay

Run `sh replay.sh` in this directory with Lean 4.34.1. [Moments.lean](Moments.lean) checks the second moment of independent sums from any centered list. Here each entry is $12(a-b)^2-2(q^2-1)$ for an ordered digit pair. [Charges.lean](Charges.lean) checks the prefix length, threshold, tail count, retained-count inequality given the collision and moment bounds, block rounding, and exponent comparisons. The [runner](replay.sh) compares [ten axiom reports](expected.log). The identification with the source, Cauchy–Schwarz on prefix occupancies, logarithm inequalities and asymptotic arguments are written proofs. No upstream rebuild was performed.

[table]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/idea.tex#L64-L77
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Statements.lean#L10-L42
[pad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/algorithm.tex#L5-L13
[restrict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Computing.lean#L74-L102
[labels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L237-L256
[palette]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/batches.tex#L5-L19
[mean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L186-L201
[kept]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L106-L112
[group]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Algorithm.lean#L14-L33
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Algorithm/Cost.lean#L126-L142
[paperrows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/algorithm.tex#L105-L123
[blocks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Model/Products.lean#L92-L130
[batches]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Algorithm/Cost.lean#L69-L104
[cross]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Algorithm/Cost.lean#L107-L124
[field]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Operations.lean#L27-L38
[saves]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Algorithm.lean#L35-L55
[time]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Time.lean#L53-L76
[school]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Schoolbook.lean#L15-L29
