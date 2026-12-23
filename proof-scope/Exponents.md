# Note 217 · How small can the exponents be?

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/logarithm.tex#L9-L15) proves that any probability law satisfying its two shift conditions has expected exponent sum of order at least $m\log m$. The [Lean statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Statements.lean#L67-L80) give the lower coefficient $61/64$ and an example costing at most $m\lceil\log_2(64m)\rceil$. Here is a sharper test of the method, allowing arbitrary dependence and any finite support.

For $m\ge1$ write $K=\sum_i k_i$ and let $A$ denote the event that all exponents are positive. Put $p_0=63/64$. A law is [admissible](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Definitions.lean#L71-L84) if

$$
\Pr(A)\ge p_0,\qquad \nu(k)\le2\nu(k-e_i)\quad(k\in A,\ 1\le i\le m).
$$

* Conditional on $A$, the smallest possible expected $K$ is given exactly below. The minimum possible upper bound on each exponent is $\lceil\log_2(1+63m/2)\rceil$.
* For the **unconditional** expectation used by Lean, put $L=\log_2 m$. As $m\to\infty$,

$$
\inf_\nu\mathbb E K=\frac{63}{64}m\left(L+\log_2 L+O(1)\right).
$$

The extra term comes from the exponent cost of vectors with a single zero. A more precise formula below determines the bounded term up to $o(1)$, including integer rounding. These statements concern the proof's cost. They give no lower bound on the number of hyperplanes required beyond the source theorem. See [the influence comparison](Influence.md) for why the distinctions matter.

## The conditional minimum

Let $Q$ be the law conditioned on $A$, $p=\Pr(A)$, and $a_j$ the probability of exponent $j$ under $Q$ at a uniform coordinate. Lowering a one to zero gives disjoint boundary points, each of mass at least half the original mass. Thus $pm a_1/2\le1-p$, so $a_1\le b=2/(63m)$. The other shifts imply $a_{j+1}\le2a_j$. This gives the cumulative bound

$$
\sum_{i=1}^j a_i\le \min(1,b(2^j-1)).
$$

It is possible to attain every one of these bounds simultaneously. Let $J_0$ be the first $j$ for which $b(2^j-1)\ge1$. Take probabilities $b2^{j-1}$ for $1\le j<J_0$, putting the remaining mass at $J_0$. They obey the internal shift ratios. Use their independent product under $Q$, assigning total mass $p_0$ to $A$. For each positive point and each coordinate equal to one, add half that point's mass to the result of changing the one to zero. The added masses sum to $p_0mb/2=1-p_0$, and every required shift holds. This also proves the stated minimum cutoff.

Summing the smallest possible tail probabilities gives

$$
\min_\nu\mathbb E[K\mid A]=m\sum_{j=0}^{J_0-1}\left(1-b(2^j-1)\right).
$$

## The unconditional minimum

Set $B=(m-1)L$ and define

$$
h(v)=\min_{j\ge1}\left(j-1+\frac{j+v/2}{2^j-1}\right).
$$

Then the sharper estimate is

$$
\inf_\nu\mathbb E K=p_0m\left(h(B)+O\left(\frac{\log_2 L}{L}\right)\right).
$$

For $v\ge0$ the first minimizing $j$ is the first with $2^{j+1}-j-2\ge v/2$. Indeed, subtracting consecutive costs in the order next minus current gives

$$
\frac{2^j(2^{j+1}-j-2-v/2)}{(2^j-1)(2^{j+1}-1)}.
$$

The threshold increases strictly, so the sign changes at most once. For large $v$ it gives $2^j$ between $v/4$ and $2v$, and $h(v)=\log_2 v+O(1)$. This implies the simpler asymptotic formula above.

### Lower bound, including dependent coordinates

Work under $Q$. For coordinate $i$ condition on the other exponents, of sum $S_i$. Let $r_j$ be the resulting probabilities on positive integers. They satisfy $r_{j+1}\le2r_j$. This law is a mixture of the prefix distributions

$$
G_a(j)=\frac{2^{j-1}}{2^a-1}\quad(1\le j\le a).
$$

Indeed $z_j=r_j/2^{j-1}$ is nonincreasing and eventually zero. Give $G_a$ weight $(2^a-1)(z_a-z_{a+1})$. Telescoping recovers $r_j$, and summing the probabilities shows the weights add to one. The mean of $G_a$ is $\mu_a=a-1+a/(2^a-1)$.

The forced boundary mass at coordinate zero has exponent cost $S_i$ per unit. Thus, conditional on the other exponents, the mean of $k_i$ plus the forced charge $S_i r_1/2$ is at least $h(S_i)$ by the mixture calculation. Boundary points for different $i$ are disjoint, so

$$
\mathbb E_\nu K\ge p\sum_i\mathbb E_Q h(S_i).
$$

To see that $S_i$ is rarely too small, put $a=L-3\log_2 L$ for large $m$. The cumulative bound above shows the expected number of coordinates below $a$ is at most $mb2^a=O(m/L^3)$. Except with probability $O(L^{-2})$ there are at most $m/L$ such coordinates. On the remaining draws all $S_i$ are at least $v=(m-1-m/L)a=B(1-O(\log L/L))$. Since the minimizing slope at $v$ is $1/(2(2^j-1))=O(1/B)$, evaluating that same line at $B$ gives $0\le h(B)-h(v)=O(\log L/L)$. The exceptional probability costs at most $O(L^{-2})h(B)=O(1/L)$. This proves the lower bound.

### Matching construction

Choose a minimizing $j$ for $h(B)$. Give $A$ mass $p_0$ and use $m$ independent draws from $G_j$ there. Add exactly the required half-masses at the one-zero boundary. Their total mass is $p_0m/(2(2^j-1))=O(1/L)$, which is below $1/64$ for all sufficiently large $m$. Put the remaining mass at the all-zero vector. No ratio condition starts outside $A$.

The other coordinates at a forced boundary point still have the product law. The full expected cost is therefore

$$
p_0m\left(\mu_j+\frac{(m-1)\mu_j}{2(2^j-1)}\right).
$$

Replacing $(m-1)\mu_j$ by $B$ changes the parenthesis by $O(\log L/L)$ since $\mu_j=L+\log_2 L+O(1)$. This proves the upper bound. The construction uses dependence between coordinates in the full law, even though its positive part is a product.

## Checks

[Rational verifier](exponents.py) · [output](exponents.log). The script builds the entire conditional optimum and its forced boundary through $m=4$, tests the cumulative formula through $m=1024$, and verifies 96 adjacent breakpoints. At selected powers up to $m=2^{4096}$ it checks admissibility of the asymptotic construction by its exact mass formulas and compares its cost with the source's [coin law](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L16-L24). The proof for general distributions is written above.
