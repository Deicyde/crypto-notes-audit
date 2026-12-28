# Note 196 · Alternating two walks that each become uniform in two steps

**After four alternating steps the identity can still have more than twice its uniform probability.** Both individual laws send every point uniformly to a point, mix the required $t$ points with equality and become exactly uniform when squared. Their sign biases vanish. This happens under the [full hypotheses of Theorem 1.3][paper].

The distinction matters because the [iteration][blocks] takes products of different laws. Testing only identical factors would miss this example. The [Lean proof][switch] compares the product to a square of an inverse-comparison law. That operation preserves precisely the effect seen here. The example does not violate Theorem 1.3 or the much longer product bound in Theorem 1.4.

## How large can the discrepancy be?

Use the [source definitions][def]. Let $r=t'$ be the length after doubling, $B=\binom t2$ and $m\ge2$ the number of independent factors. Suppose $3t\le n$, the threshold holds, each law has $a_t\le2$ and **at least one** sends each point uniformly to a point. Then

$$
a_r(\mu_1\cdots\mu_m)
\le 1+\frac{\binom r2}{B^m}+n^{-1000m}.
$$

For even $n$ with $t(t-1)\ge n+2$, the alternating examples below strictly exceed the first two terms, at every $m$. The entire excess above those terms comes from levels $t+1,t+2$, where [finding 63](../../../findings-62-65/Levels.md) concerns a missing range restriction.

To prove the upper bound, write $M_{ik}$ for the matrix of law $i$ in [level $k$][levels], including the diagram multiplicities. By the [collision identity][collision] and the [level expansion][expansion], $x_{ik}=\binom tk\|M_{ik}\|_F^2$ sums to at most one over $1\le k\le t$ for each $i$. The product matrix at level one vanishes because this level is the nonconstant part of the one-point representation. For $2\le k\le t/4$, submultiplicativity of the Frobenius norm bounds the contribution by

$$
\frac{\binom rk}{\binom tk^m}\prod_i x_{ik}.
$$

Successive ratios of the binomial prefactor are at most $(r-k)(k+1)/(t-k)^2\le41/90$ within this range. Summing the products of $x_{ik}$ costs at most one, giving the claimed leading term.

For clarity, let $A_i$ be the matrix on the sum of all levels above $t/4$ in the $r$-tuple space. The [longer-tuple estimate][long] gives $\operatorname{tr}((A_i^* A_i)^2)<n^{-2000}$ after shortening. Indeed put $u=t\log t/\log n$, $\ell=t+\lfloor u/16\rfloor$. The trace over the entire longer space is at most $\exp(u/153)/n$ by the entry cost bound. For $k>t/4$ the multiplicity ratio is at most $\exp(-4(\ell-r)/17)$, since $\ell\le17t/16$. Now $\ell-r\ge3u/80-1$ and $u\ge10^6\log n$ as in the [earlier calculation](../../../findings-62-65/Levels.md#why-the-large-levels-cost-so-little).

Cauchy–Schwarz on $\operatorname{tr}(A_1^*A_1 A_2 A_2^*)$ bounds $\|A_1 A_2\|_F^2$ by $n^{-2000}$. Every subsequent factor has squared operator norm at most $\sqrt{\operatorname{tr}((A_i^* A_i)^2)}<n^{-1000}$. This proves the high-level term without taking a quotient by $\binom tk$ there.

## The two laws

Write $U$ for uniform on $S_n$, $*$ as a superscript for inversion, and juxtaposition for convolution. Take two edge-disjoint perfect matchings on the labels, for example alternate edges of an even cycle. Fix an edge $e$ of the first matching. Choose the first matching with probability $1/(n-1)$ and the second otherwise, then a uniform edge of the chosen matching. Call its distribution $p$. Let $F$ send $e$ to this edge by a permutation uniform subject to that condition.

Put $N=\binom n2$. Every vertex has inclusion probability $2/n$, so every label has uniform image under $F$, whether inside or outside $e$. Also $p_e=1/N$. Thus the overlap of the chosen edge with $e$ has the same distribution as under a uniform edge. Its values are $0,1,2$, and the mean and probability of two determine the distribution. For the second independent permutation the image law of an edge depends only on this overlap, by right invariance under the stabilizer of $e$. Therefore $F^2$ sends $e$ uniformly to an edge. Right invariance then gives $F^2=U$.

Put $d=n(n-3)/2$. Define a signed measure $P$ by its density relative to $U$, with $z=|g(e)\cap e|$,

$$
n!P(g)=N\mathbf1_{z=2}-1-(n-1)\frac{z-4/n}{2-4/n}.
$$

It has total mass and every one-point transition equal to zero. Indeed $\mathbb E_U z=4/n$, $\mathbb E_U z^2=4/n+2/N$, so both the total and the weighted sum of $z$ vanish. By symmetry these determine the one-point transitions within and between $e$ and its complement. Also $P^2=P$. The first term averages over the stabilizer, which fixes $P$ under convolution. The other terms vanish against $P$ because they are linear combinations of point-transition indicators.

The measure $F^*F-U$ has the same zero sums and is invariant on both sides under that stabilizer. Its density thus depends only on $z$, leaving one dimension after the two constraints. Evaluating at the identity gives

$$
F^*F=U+cP,\qquad c=\frac{N\sum_x p_x^2-1}{d}=\frac{2(n-2)}{n(n-1)}.
$$

For $i\le n-2$, the expected number $T_i(P)$ of fixed ordered distinct $i$-tuples is $\binom i2$, extending expectation linearly. The stabilizer has $1+i+\binom i2$ orbits indexed by the positions occupied by members of $e$. The uniform term subtracts one. For a uniform permutation conditioned to send one specified point to another, the trace is $1+i$ for equal points by orbit counting, and $1-i/(n-1)$ otherwise by averaging. Applying these values to the four indicators in $z$ shows the last term subtracts $i$.

## The omitted levels and the actual product

Put $M=\binom n{t+2}$. Use the [signed block measures](../Walks.md#two-levels-invisible-to-t-points) $J=E_{10}$ and $J_0=E_{00}$ on two blocks of size $t+2$ differing by two labels on each side. Concretely $J_0$ is uniform on the setwise stabilizer of the first block, weighted by the sign on that block. Left translate by a permutation taking the first block to the second to obtain $J$. Then $J^2=0$ by transposing the two labels in the first block missing from the second, and $J^*J=J_0=J_0^2$. All cross terms with $F$ and $F^*$ vanish. For each fixed source and target edge, transpose two labels inside the relevant block avoiding the edge on the adjoining side. This preserves the edge condition and reverses the weight. For $i<n$, $T_i(J_0)=\binom{i+1}{t+2}$ because the stabilizer average vanishes unless at most one block label is absent from the tuple.

Set $\alpha=1/\sqrt{Bc}$, $\delta=(1-\alpha^2)/(2M)$ and

$$
A=(1-\alpha)U+\alpha F+\delta J.
$$

Here $Bc>1$ by $t(t-1)\ge n+2$, and $M\delta\le1-\alpha$ guarantees nonnegative weights since the absolute density of $J$ is at most $M$. The two laws are $A$ and $A^*$. Both square to $U$. Both have uniform one-point transitions, as the signed term cancels there. Their sign expectations vanish since their squares are uniform. Yet

$$
A^* A=U+B^{-1}P+\delta^2 J_0 .
$$

For $m$ alternating factors the collision score at $i\le n-2$ is therefore exactly

$$
1+\binom i2 B^{-m}+\delta^{2m}\binom{i+1}{t+2}.
$$

Indeed, taking the inverse product times the product and cycling factors inside the trace gives $T_i((A^*A)^m)$. The formula includes $m=1$, giving $a_t=2$. At $i=r$ the last term is positive. Pascal’s identity locates it at exactly the two indicated levels.

Take $t=10^9$ and $n=t(t-1)-2$. Then $\log t>20$, $\log n<42$, $3t\le n$ and the threshold holds. At the identity the [relative error after removing the sign][def] for $(A^*A)^2$ is $d/B^2+M\delta^4>1$ because $d/B^2=2n(n-3)/(n+2)^2$. Even six alternating factors give error greater than $3/n$. These are short products. The [whole-group theorem][whole] uses many more factors and the [actual comparison][comparison] allows unequal laws throughout.

Run `python3 -I -B score.py` and compare [score.log](score.log). The [check](score.py) enumerates all 40,320 permutations at $n=8,t=4$, using right invariance to compute products by pair images and directly multiplying the signed measures. This finite model checks the algebra outside the threshold. The large-instance arithmetic is checked separately. The proofs above are written arguments.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L39-L50
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Definitions.lean#L48-L73
[blocks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Third.lean#L29-L45
[switch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L113-L118
[levels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/levels.tex#L3-L16
[collision]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L26-L36
[expansion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Levels.lean#L42-L61
[long]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L72-L107
[whole]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L54-L63
[comparison]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L69-L73
