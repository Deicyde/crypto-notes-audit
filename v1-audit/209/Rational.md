# Note 209 · Can a larger field improve the error at the first degree transition?

**No. The entire distribution of the sets of wrong inputs can be preserved over the rationals.** The [characteristic-zero lower bound][theorem] survives. At the first transition after error $2^{-n}$ we can determine the exact answer through ten bits and prove an interval of degree $n-1$ whose length, in units of $2^{-n}$, tends to infinity.

## What transfers

The [paper's linear system][fix] preserves zeros but could add more. The [formal proof][average] needs a real polynomial with a specified nonzero set. Its [transfer lemma][support] applies rational linear functionals separately and takes the union of their supports. The resulting polynomial may have a different nonzero value at zero. Dividing by that value recovers the paper's normalization.

Here is an independent check for the full [probabilistic degree definition][degree]. Write $N=2^n$. In the multilinear monomial basis of degree at most $d$, impose the correct value on every input where a given draw is correct. This system has entries in $\{0,1\}$. Its rank and augmented rank are unchanged over any characteristic-zero field. Each wrong input forbids one extra equality. That equality cannot hold throughout the rational solution space, since row reduction gives the same parametrization over the original field. With $b$ wrong inputs, choose each free variable in $\{0,\ldots,b\}$. Each proper affine hyperplane covers at most a $1/(b+1)$ fraction of the grid. Thus some rational solution has **exactly** the same errors, including when the solution space is a single point. No embedding of the original field into the reals is needed.

Retain the weights to preserve the distribution of error sets. To minimize the worst error at fixed degree instead, take one variable per realizable error set and minimize $e$ subject to nonnegative weights summing to one and each input's total error weight at most $e$. At an optimal vertex with $s$ positive weights, the normalization and $s$ independent tight input rows suffice to determine the weights and $e$. Hence $s\le N$. Cramer's rule and the row norm bound give a common denominator at most $(s+1)^{(s+1)/2}$. Rational weights suffice for the optimum, though an arbitrary prescribed law may have irrational weights. The [endpoint at degree $n-1$](README.md) needs all $N$ draws. For [arbitrary probability spaces][space] the conversion to a finite law only needs to dominate the error guarantees. Exact pattern preservation here starts from a finite law, as in [Definition 1.1][definition].

## Where degree $n-1$ stops being necessary

Let $e_n$ be the least worst-case error at degree at most $n-2$ for OR in characteristic zero. The degree is exactly $n-1$ throughout $[2^{-n},e_n)$ by the one-error construction in the [endpoint check](README.md).

| $n$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $e_n$ | $5/16$ | $1/6$ | $3/32$ | $5/103$ | $11/437$ | $1/78$ | $4/601$ | $2/585$ |

Even in this range one cannot insist on integral coefficients for every error pattern. For three bits, mix the optimal degree-one law with $(x_1+x_2+x_3)/2$ with probability $1/33$ for the latter. The error remains at most $1/3$. The added draw is correct at zero and on every weight-two input. Those four values force its three linear coefficients to be $1/2$.

### Exact certificates for the table

If a draw $P$ is correct at zero, let $E$ be its nonzero errors and set $c_x=(-1)^{|x|}(P(x)-1)$ there. The condition for a degree at most $n-2$ table is exactly

$$
\sum_{x\in E}c_x=1,\qquad \sum_{x\in E}c_x x=0.
$$

Indeed the alternating sums of $P-1$ and each $x_i(P-1)$ vanish, since every monomial omits some coordinate. Conversely the first sum condition kills the top multilinear coefficient and the remaining conditions then kill each coefficient of degree $n-1$. Thus zero is in the affine span of the errors. In particular they cannot all have the same Hamming weight.

The [checker](rational.py) verifies two certificates for each dimension using only exact arithmetic.

* Give each vertex a price depending on its weight, with price one at zero. Every draw must pay at least one in total mistakes. To verify this for a draw correct at zero, take a minimal subset witnessing the affine span condition. On $k$ points its coordinate matrix has rank $k-1$ because adjoining the row of ones gives independent columns. A single nonzero point cannot suffice. For $2\le k\le4$, enumerate $k-1$ independent binary rows, recover the relation by cofactors, then append all possible compatible coordinates up to permutation. For $k\ge5$, at least two distinct weights occur. Four times the smallest price plus the second smallest layer price suffices. If the total price is $C$, averaging gives error at least $1/C$.
* Assign mass one to the constant one before normalization. For each listed pattern build a table from its relation, check its degree by multilinear inversion and permute its coordinates uniformly. The weighted number of errors in each nonzero layer is exactly the size of that layer. Total mass is $C$, so normalization gives error exactly $1/C$ everywhere.

## A growing interval in every large dimension

Suppose a draw correct at zero has at most $K$ mistakes, with $K\ge3$. For the minimal subset above take $k-1$ independent coordinate rows and adjoin the ones row. The resulting integer determinant has magnitude at least one. Each cofactor has magnitude at most $K^{K/2}$ by Hadamard's inequality. The normalized relation therefore has $\sum |c_x|\le B=K^{K/2+1}$. Since $\sum c_x(|x|-n/2)=-n/2$, some error has $\big||x|-n/2\big|\ge n/(2B)$.

Give every vertex in those two tails price $K+1$ and every other vertex price one. Zero is in the tails. Every draw pays at least $K+1$, including draws with more than $K$ mistakes. By the binomial tail bound,

$$
e_n\ge \frac{K+1}{2^n\left(1+2K\exp(-n/(2B^2))\right)}.
$$

Take $K=\lfloor(1-\eta)\log n/\log\log n\rfloor$ for any fixed $0<\eta<1$. Then $B^2=n^{1-\eta+o(1)}$, so $2^n e_n\ge(1-o(1))\log n/\log\log n$ by letting $\eta$ decrease to zero. The [explicit upper bound](Carry.md) gives $2^n e_n\le\log_2 n+O(\sqrt{\log n})$. This checks the field transfer in a range where even a constant-factor error increase can matter. It does not replace the proof for general errors.

Run `python3 -I -B rational.py | diff -u rational.log -` for the [finite certificates](rational.log). The general proofs are written. No Lean rebuild was used for this check.

[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L27-L32
[fix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/or.tex#L5-L14
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L20-L40
[support]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Facts.lean#L167-L185
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Definitions.lean#L29-L38
[space]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Sanity.lean#L87-L113
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L9-L13
