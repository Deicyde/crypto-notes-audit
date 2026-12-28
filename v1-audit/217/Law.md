# Note 217 · Can dependence remove the logarithm?

**Dependence helps even for three planes, but the logarithm survives.** We computed the exact minimum of [Lean's expected exponent sum][degree] for every finite number of planes. The full optimization reduces to choosing at most two integers and a mixing probability. For three planes, no law whose coordinates are independent conditional on positivity attains the minimum.

This refines [the earlier conditional and asymptotic calculation](../../proof-scope/Exponents.md). [Section 5][paper] gets the order of growth right. [Theorem 1.1][proof] uses an upper bound from one admissible law, so reducing the minimum only improves the available bound. As in [finding 75](../../proof-scope/Influence.md), the quantity optimized here is the sum of the exponents. It can exceed the degree of the polynomial on the cube.

## Exact formula

Write $K=\sum_i k_i$, let $A$ mean all coordinates are positive, and set $p_0=63/64$. The [conditions][degree] are $\nu(A)\ge p_0$ and $\nu(k)\le 2\nu(k-e_i)$ for every $k\in A$ and every coordinate $i$. For $m\ge 1$ put $b=2/(63m)$ and $c=(m-1)/2$. For each integer $j\ge1$ define

$$
G_j(s)=\frac{2^{s-1}}{2^j-1}\quad(1\le s\le j),\qquad
q_j=G_j(1),\qquad \mu_j=j-1+jq_j,\qquad h_j=\mu_j(1+cq_j).
$$

Here $\mu_j$ is the mean of $G_j$. The minimum over all admissible laws is

$$
\boxed{\min_\nu \mathbb E_\nu K=p_0m\min_w\sum_j w_j h_j},
\qquad \sum_jw_j=1,\quad w_j\ge0,\quad \sum_jw_j q_j\le b.
$$

One can restrict to at most two nonzero weights and $j\le\lfloor1+2h_r\rfloor$, where $r$ is one more than the first index with $q_j\le b$. When $m=0$ the cost is zero.

## Why two-coordinate marginals suffice

Set $p=\nu(A)$, $Q=\nu(\cdot\mid A)$ and $I_i=\mathbf1_{k_i=1}$. Every positive vector with $k_i=1$ forces at least half its mass onto the vector obtained by replacing that one by zero. All these targets are distinct. They cost $K-1$ each per unit of mass. Therefore

$$
\frac1m\sum_i \mathbb E_Q I_i\le\frac{2(1-p)}{mp}\le b,
\qquad
\mathbb E_\nu K\ge p\,\mathbb E_Q\left[K+\frac12\sum_{i\ne l} I_i k_l\right].
$$

For $m>1$ the expression in brackets is the sum over unordered pairs $(X,Y)$ of coordinates, divided by $m-1$, of

$$
X+Y+c\big(\mathbf1_{X=1}Y+\mathbf1_{Y=1}X\big).
$$

The two-coordinate marginal of $Q$ still satisfies the mass ratios between positive points, by summing over the remaining positive coordinates. Thus its mass at $(x,y)$ divided by $2^{x+y}$ is nonincreasing in each argument. Decomposing this finite function into weighted indicators of its positive superlevel sets expresses the marginal as a mixture of laws proportional to $2^{x+y}$ on **lower sets**. Such a set contains every positive pair below any pair it contains.

In one such component, $Y$ given $X=x$ has law $G_j$ where $j$ is the last column in row $x$. Row lengths decrease weakly with $x$. Hence $\mathbb E[Y\mid X=1]\ge\mathbb E Y$, and likewise with the coordinates exchanged. Replacing the component by the product of its two marginals can only decrease the pair cost and preserves both probabilities of one. This replacement is made separately inside each component. The inequality need not hold for their mixture.

Each marginal within the component is itself a mixture of $G_j$ by conditioning on the other coordinate. For two independently drawn cutoffs $u,v$, the product law has pair cost

$$
\mu_u+\mu_v+c(q_u\mu_v+q_v\mu_u)
=h_u+h_v+c(q_u-q_v)(\mu_v-\mu_u)\ge h_u+h_v.
$$

The sign follows because the means strictly increase and the probabilities of one strictly decrease. Average the two cutoff distributions over components and then over pairs to get $w$. Its average $q_j$ equals $m^{-1}\sum_i\mathbb E_Q I_i$. The total cost is at least $pm\sum_jw_jh_j$, as required. For $m=1$ the same superlevel argument in one dimension gives a mixture of $G_j$ directly.

## Attainment and finite search

Assign mass $p_0$ to $A$. Conditional on $A$, draw **one common cutoff** $j$ with weights $w_j$ and then draw all $m$ coordinates independently from $G_j$. Each component obeys the positive shift ratios. Add exactly the required half-masses at the one-zero targets, using $p_0m\sum_jw_jq_j/2\le 1-p_0$ in total, and put any remainder at the all-zero vector. No ratio starts outside $A$. Given $j$, the other coordinates at a forced target have mean $\mu_j$ each. This gives the claimed cost including the boundary.

For the finite search, maximize $\min_j(h_j+\lambda(q_j-b))$ for $\lambda\ge0$. Every such value lower-bounds the weighted minimum. Since $q_r<b/2$, the line for $r$ makes the value negative when $\lambda\ge2h_r/b$. On the remaining interval $h_r+\lambda q_r\le2h_r$, so every $j$ with $j-1>2h_r$ is excluded. At an interior maximum the active slopes bracket zero, so mixing at most two active indices gives average $q_j=b$. At a maximum at zero some active slope is nonpositive and that index alone is feasible. In either case the lower bound is attained.

## A strict difference at three planes

The optimizing weights are $65/192$ on cutoff six and $127/192$ on seven. The multiplier $308971/2667$ certifies the value in the formula. With this common cutoff the expected cost is $2918059/170688$. Drawing each coordinate's cutoff separately gives the same one-coordinate marginals on $A$ and the same conditional cost, but the full cost rises to $68951/4032$, an increase of $325/64008$.

In fact **every** product law on $A$ loses here. Its one-coordinate marginals are mixtures of $G_j$ by the positive shift ratios. Independent cutoff draws in any pair give a strict loss in the pair inequality unless both cutoffs are the same deterministic integer. But the positive multiplier forces the average probability of one to be exactly $2/189$, strictly between $q_7$ and $q_6$.

Run `python3 -I -B law.py` and compare [the transcript](law.log). The [rational checks](law.py) enumerate 12,869 nonempty lower sets in an eight-by-eight grid, materialize the complete laws through four planes, and verify supporting lines for selected sizes up to $2^{128}$. The reduction for all finite laws is a written proof. The [formal lower bound][bound] and the open question about slicing every edge are unchanged.

[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Definitions.lean#L69-L84
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/logarithm.tex#L5-L15
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing.lean#L58-L77
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Statements.lean#L65-L80
