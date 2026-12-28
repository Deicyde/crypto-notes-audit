# Note 202 · Does the probability estimate depend on how the code is presented?

**It does for an intermediate estimate.** Take a uniform code at the first nonempty list cutoff of Theorem 1.1 and write its generator matrix in reduced row echelon form. For a fixed two-message list, the probability of exceeding the paper's potential threshold can be over $2^{1463}$ times the bound used for a random matrix. The code distribution itself is unchanged.

**The theorem survives.** Both [the paper][proof] and [Lean][markov] apply the estimate to a matrix with independent uniform entries. They pass to [the stated distribution on codes][defs] after treating all lists together. We checked that passage exactly, proved an independent bound for uniform full-rank matrices, and bounded the actual failure probability in the example between $2^{-664}$ and $2^{-663}$. The theorem allows $2^{-16}$.

## Three ways to choose a matrix

Let $G$ have $k$ rows and $n$ columns. Compare independent uniform entries, the same law conditioned on rank $k$, and the unique reduced row echelon generator of a uniform $k$-dimensional subspace. The last two give identical distributions of row spaces. Only the second gives every ordered basis of a given space equal weight.

Write $B$ for the formal [bad-list event][bad], $H$ for rank $k$, and $D$ for failure of [Theorem 4.1's simultaneous list conclusion][general]. In the first law,

$$
\Pr(B)=1-\Pr(H)+\Pr(H)\Pr_{\rm code}(D),
\qquad
\Pr(H)=\prod_{i=0}^{k-1}(1-q^{i-n}).
$$

Indeed a matrix of deficient rank has a nonzero kernel message giving the bad pair with zero. At full rank, take any $\ell+1$ distinct messages. If $a_i$ symbols agree with the chosen center at coordinate $i$, the bad-list score is $\sum_i\max(a_i-1,0)$. Replace a center symbol with no matches by any symbol present there. This preserves the score. Now the total Hamming distance is **exactly** $\ell n$ minus that score. In the reverse direction even before replacement the distance is at least this quantity. Thus the existence of a bad list is equivalent at full rank to failure on distinct codewords, including equality at the cutoff.

The rank formula counts ordered independent rows. Every eligible code has the same [number of ordered bases][law]. These facts give the identity and in particular $\Pr_{\rm code}(D)\le\Pr(B)$. The [upstream proof][transfer] uses just this direction.

## What breaks under row reduction

Take $n=240$, $k=120$, $R=1/2$, $\varepsilon=1/4$ and $q=2^{14}$. These satisfy [Theorem 1.1][main] with $q\ge10^4$ and $\varepsilon n/60=1$. For the flag with singleton parts $\{0\},\{e_1\}$, let $Z$ be the number of zeros in row one. By the [potential definition][pot] at gain $q$, its column product is $Y=(1+q)^Z$. The [proof's threshold][gain] is

$$
\tau^n=q^{180}/4^{240}=2^{2040},\qquad Y\ge\tau^n\ \Longleftrightarrow\ Z\ge146.
$$

The one-partition estimate at $\mu=2.29$ is $M=9.16^{240}/q^{180}<2^{-1752}$. A quick lower bound already disproves its use after row reduction. More than half of the uniform subspaces have a generator $[I\mid W]$. Indeed the probability that the first $k$ independent uniform columns span is at least $1-\sum_{i=1}^k q^{-i}>1/2$, and that event implies full rank. Conditional on this chart, $W$ is uniform. The first row has 119 forced zeros. Specifying another 27 zeros suffices, so the probability exceeds $q^{-27}/2=2^{-379}$.

Here are the [exact counts][counts], summarized by the floor of the base-two logarithm.

| Quantity | Floor |
|---|---:|
| Independent matrix, $\Pr(Z\ge146)$ | −1817 |
| Uniform full-rank matrix, $\Pr(Z\ge146)$ | −1817 |
| Bound $M$ | −1754 |
| Row-reduced matrix, $\Pr(Z\ge146)$ | −290 |
| Row-reduced probability divided by $M$ | 1463 |

For the first two laws the first row is respectively uniform and uniform nonzero. Put $V(d,w)=\sum_{i=0}^{\min(d,w)}\binom di(q-1)^i$ for the ball volume. Their probabilities are $V(n,94)/q^n$ and $(V(n,94)-1)/(q^n-1)$.

For the last law let $D_i$ count the $k$-subspaces of dimension-$n$ space zero in the first $i$ coordinates. This is the Gaussian binomial coefficient for $k$-planes in $n-i$ dimensions, with $D_{n-k+1}=0$. Exactly $D_i-D_{i+1}$ codes have their first pivot at position $i+1$. For each such pivot pattern the first row has $r=n-k-i$ freely chosen entries and one forced nonzero. Hence

$$
\Pr_{\rm reduced}(Z\ge146)=\frac1{D_0}\sum_{i=0}^{n-k}
(D_i-D_{i+1})\,\frac{V(n-k-i,93)}{q^{n-k-i}}.
$$

This is a counterexample to changing the generator law in an intermediate step. The source makes no such change.

## Independent check of the actual failure probability

At these parameters the only list size required is one. The minimum total distance of two words to a center is their mutual distance, attained at either word. Failure therefore means that the code contains a nonzero word of weight at most 60. This requires 180 zeros in a difference word. Exceeding the potential threshold alone is insufficient.

Under a uniform full-rank generator, each of the $J=(q^k-1)/(q-1)$ message lines maps to a uniform ambient line. Its chance of low weight is $p=(V(n,60)-1)/(q^n-1)$. Two distinct lines map to a uniform ordered pair of distinct lines by change of basis. Sampling without replacement makes the probability both qualify at most $p^2$. Consequently

$$
Jp-\binom J2p^2\ \le\ \Pr_{\rm code}(D)\ \le\ Jp.
$$

Both bounds have base-two logarithm between $-664$ and $-663$. The interval width is less than $2^{-664}$ times its upper endpoint. This calculation uses neither the potential nor the paper's union bound over flags.

## Full rank breaks independence but preserves the bound

For **every** fixed flag, conditioning an independent matrix on full rank can only decrease the expected product of the potentials. Here is a separate argument that also covers the entropy choice of gain.

Expand the [product of sums][pot] over subsets and representatives. Every coefficient is nonnegative. Each summand tests that column $i$ lies in some linear subspace $U_i$ of the column space $V$, because equality of symbols is a homogeneous linear equation. The constant term uses $U_i=V$. For each summand,

$$
\Pr(\forall i,\ g_i\in U_i\mid H)\le\prod_i |U_i|/|V|.
$$

To prove this, draw independent columns uniformly inside the specified subspaces. Free them one by one. With all the other columns fixed, the choices of the current column that prevent full rank are either empty, all of $V$, or the hyperplane spanned by the others. Denote this set by $T$. Each translated intersection $U_i\cap(T-v)$ injects into $U_i\cap T$ by subtraction of any one member when nonempty. Averaging over translations gives $|U_i||T|\le |V||U_i\cap T|$. Thus freeing the column cannot decrease the full-rank probability. Iteration and conditional probability give the claimed inequality. Summing with the original coefficients proves the product bound without assuming conditional independence.

## Reproduction and limits

[Condition.lean](Condition.lean) proves the translation inequality, the one-column count, its iteration for arbitrary finite column sets closed under subtraction, and the application to columns spanning a vector space. It also checks the numerical threshold and constant comparison. [Eleven reports](Condition.log) use only standard Lean axioms. The expansion into sums, the basis counts and the list arguments are written proofs.

[bases.py](bases.py) uses exact integer counts for the large example. For an independent check it enumerates all 23,210 matrices of sizes $2\times5$, $2\times4$ and $2\times3$ over fields of orders two, three and five respectively. It verifies every first-row weight cutoff and a three-message potential under both random-matrix laws. The example over the large field uses counting, with no enumeration of that field. Run Lean 4.34.1 with the pinned Mathlib environment on Condition.lean, and Python 3.10 or later on bases.py with assertions enabled.

[counts]: bases.log
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/tex/code.tex#L15-L35
[markov]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/GeneralBound/UnionBound.lean#L40-L55
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/Definitions.lean#L25-L35
[bad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/GeneralBound/BadLists.lean#L22-L27
[general]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/tex/code.tex#L5-L11
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/GeneralBound/RandomMatrix.lean#L41-L68
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/GeneralBound.lean#L66-L83
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/Statements.lean#L24-L31
[pot]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/tex/position.tex#L42-L63
[gain]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/tex/code.tex#L52-L60
