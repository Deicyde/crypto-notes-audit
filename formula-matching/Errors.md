# Note 154 — the scale of unrestricted entrywise error

For even $n$, write $R_n(\theta)$ for the **minimum** PSD rank of any nonnegative table within entrywise error $\theta\ge0$ of the [unshifted odd-cut slack table](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L26-L29) of $K_n$. The table may use independent errors for every pair. No affine structure is required.

**Criterion.** Along the even orders, $R_n(\theta_n)\ge 2^{bn}$ eventually for some $b>0$ if and only if $\theta_n\le 2^{-an}$ eventually for some $a>0$.

The [discussion in the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/limits.tex#L8-L8) gives exponential-precision lower bounds and cites a subexponential upper bound for errors on a fixed stretched-exponential scale. The argument below also covers, for example, $\theta_n=2^{-n/\log_2 n}$. It is a written derivation, with no claim of priority. The [affine-row case](Affine.md) is different. A table of approximate trace products need not represent inequalities on the original matching vectors.

## Sufficiency, including arbitrarily small fixed exponential rates

Use the [degree-eight expander family](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Graphs/Expanders.lean#L18-L44) with a fixed admissible $L$, and put $D_0=8+2L$. Given $a>0$, set $\kappa=\min(a,1/D_0)$ and $q=\lfloor\sqrt{\kappa n/2}\rfloor$. For all large $n$, $q\ge2$ and $v=2q^2$ lies between $\kappa n/4$ and $\kappa n$. The gadget has even order $n'=D_0v\le n$.

Restrict the rows to odd subsets of the first $n'$ vertices, and the columns to all perfect matchings of the gadget graph $\Gamma(G,L)$ completed by a fixed matching on the other vertices. This preserves crossings and does not increase PSD rank. The entrywise error is at most $2^{-an}\le 2^{-v/2-1}$ eventually. By [Remark 5.12](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L169-L171), also [formalized upstream](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Matching/Rank.lean#L104-L108), the restricted table has PSD rank at least $4^v/(2n')=2^{\Omega(n)}$. The constant can depend on $a$.

## Necessity by an explicit polynomial

We construct subexponential rank along any subsequence with $0<\theta\le1$ and $\log(1/\theta)=o(n)$. Put $k=\lceil\log_2(n/\theta)\rceil$, so eventually $1\le k<n$ and $k=o(n)$. We need a polynomial $q(t)$ satisfying the following three conditions.

* $q(t)\ge1$ for $-1\le t\le0$.
* $|q(t)|\le1$ on the entire real interval $[0,n]$.
* It vanishes at the integers $1,\ldots,k$ and has $|q(t)|\le e^{-k}$ for $k\le t\le n$.

For each $a_j=2^jk<n$ with $j\ge0$, set $m_j=\lceil2k\sqrt{n/a_j}\rceil$. With $T_m$ the Chebyshev polynomial of the first kind take

$$
q(t)=\prod_{r=1}^k(1-t/r)
\prod_j
\frac{T_{m_j}((n+a_j-2t)/(n-a_j))}
     {T_{m_j}((n+a_j)/(n-a_j))}.
$$

Each Chebyshev ratio is at least one for $t\le0$, and has absolute value at most one on $[0,n]$. This follows from $T_m(\cos x)=\cos(mx)$ and $T_m(\cosh x)=\cosh(mx)$. On $[a_j,n]$ its numerator has absolute value at most one, while its denominator is at least $e^{4k}/2$ since

$$
\operatorname{arcosh}\frac{n+a_j}{n-a_j}
=2\operatorname{artanh}\sqrt{a_j/n}\ge 2\sqrt{a_j/n}.
$$

Thus each active ratio contributes at most $e^{-3k}$ in absolute value. On $[0,k]$, writing $s=\lfloor t\rfloor$, the first product has magnitude at most $s!(k-s)!/k!\le1$ by bounding the factors on either side of $s$. On $[k,n]$ it has magnitude at most $(et/k)^k$ by $k!\ge(k/e)^k$. If $J$ ratios are active, then $J\ge1$ and $t/k\le 2^J$, including at $t=n$ when $n/k$ is a power of two. Consequently $|q(t)|\le\exp(k(1+J\log 2-3J))\le e^{-k}$. The conditions follow. Also

$$
\deg q=k+\sum_jm_j\le k+3\sqrt{nk}\sum_{j\ge0}2^{-j/2}<12\sqrt{nk}.
$$

Now define $F(c)=(c-1)(1-q(c-1)^2)$. This polynomial is nonnegative everywhere on $[0,n]$, including $c<1$ because both factors are then nonpositive. At integer $1\le c\le n$, the error from $c-1$ is at most $n e^{-2k}\le\theta$. The degree $D=1+2\deg q$ is $o(n)$.

## Why this gives small PSD factors, even near the exponential scale

Fix a perfect matching $M$ and let $x$ be the Boolean indicator of a row. On the Boolean cube,

$$
c=\sum_{\{i,j\}\in M}(x_i-x_j)^2,\qquad
n-c=n/2+\sum_{\{i,j\}\in M}(1-x_i-x_j)^2 .
$$

The column $F(c)$ is a sum of squares of polynomials in the $n$ vertex bits, each polynomial of degree at most $D$. Here are the details to avoid any assumption about square roots of entrywise approximants. Factor $F$ over the reals. Roots strictly inside $[0,n]$ have even multiplicity. Each real linear factor from the endpoints or outside the interval can be oriented to be nonnegative on $[0,n]$, hence is a nonnegative combination of $c$ and $n-c$. Each such factor is therefore a sum of squares of degree-one polynomials in $x$. Each interior double root or complex conjugate pair gives a factor $(c-u)^2+w^2$ with real $u,w$, whose squared polynomials have degree at most two in $x$. The remaining constant is positive, by evaluation at an interior nonroot. Multiplying sums of squares adds the degree bounds.

Reduce powers using $x_i^2=x_i$. Let $p(x)$ list all squarefree monomials of degree at most $D$. For column $M$, let $B_M$ be the sum of the outer products of the coefficient vectors of the polynomials being squared. With row matrix $p(x)p(x)^\top$, the trace product is $F(c)$. This proves

$$
R_n(\theta)\le \sum_{j=0}^{D}\binom nj\le(en/D)^D=2^{o(n)}
$$

for large $n$, using $D/n\to0$. The binomial estimate follows by weighting the sum by $(D/n)^j$. Counting monomials in the vertex bits is essential here. A bound of the form $n^{O(D)}$ would not suffice for all these sequences.

Finally, if no eventual exponential upper bound on $\theta_n$ holds, choose increasing even $n_j$ with $\theta_{n_j}>2^{-n_j/j}$. Capping these errors at one gives a subsequence covered by the construction, which rules out any eventual exponential lower bound. This argument also allows zero tolerance at other orders. If strict positivity is desired in the construction, use half the tolerance and add the other half as a constant table, costing at most one further PSD dimension.

[The checker](errors154.py) runs with `python3 errors154.py`. It uses integer Chebyshev recurrences and rational evaluations on quarter-integer grids, then counts the features of a larger finite example. [The log](errors154.log) records these tests. The interval, factorization and asymptotic arguments above are mathematical proofs, not results of the finite grid tests or a Lean replay.
