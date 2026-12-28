# Note 141. Which primes does Theorem 1.2 need?

**Every prime up to the domain bound is essential for a uniform theorem when the arity bound is at least three.** Even testing all the other primes together cannot replace a missing one. For linear equations modulo a prime $p$, all coefficient fields of characteristic different from $p$ give exactly the same surviving tuples in every round. In characteristic $p$, one round recovers the projections of all solutions to the constraints visible at that level.

The [paper's algorithm](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L17-L40) and [theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L42-L65) pass this check. The [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Statements.lean#L16-L36) chooses a threshold from $d,r$ before quantifying over languages, variables and instances. Its [actual test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L58-L94) fixes a whole table on the target scope, including zeros at the other entries. The [criterion used downstream](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Algorithm.lean#L16-L43) asks for a single nonempty family passing every required test against itself. Each witness may depend on the target and prime.

This sharpens the scope of [finding 38](../../FINDINGS.md). The [seven-variable example](../../levels-and-shifts/Primes.md) lies outside the Taylor hypothesis. The [tractable Boolean example](../../v1-audit/141/README.md) changes which partial solutions survive for a nonaffine relation. Here the examples stay inside the theorem's language and arity bounds and change the **decision** if a required test is removed. The printed algorithm retains that test. There is no new defect.

## Removing even one interior prime

Fix $2\le p\le d$ prime, $r\ge3$ and any level $k$. The [upstream ternary language and proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Examples.lean#L92-L123) use $x-y+z$ as a Taylor operation. The result called `smaller_primes_fail` assumes a cutoff strictly below $p$. The proof uses that inequality only to obtain coprimality.

Take the [unsolvable flow instance](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/LichterPago/Tseitin.lean#L157-L185) for $p$ at level $2k$. Its [local tables](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/LichterPago/Tseitin.lean#L20-L24) agree under restriction up to row permutations, and the row count and each positive tuple count divide a power of $p$. Retain supported tuples on at most $k$ variables. For each such $z$ on $T$, give $y$ on $U$ the count of rows on $T\cup U$ agreeing with both, divided by the count of $z$ on $T$. This uses at most $2k$ variables. The denominator is a unit in every commutative ring in which $p$ is invertible. The [source conditioning lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/LichterPago/LocalDistributions.lean#L101-L109) uses finite coefficients. The counting argument also works for infinite rings.

Summing over an added variable partitions the rows, including when that variable is already in $T$. Incompatible assignments have weight zero. A contributing row restricts to a supporting row on $U$. At $T$ the resulting table is the point mass at $z$. This family contains the empty assignment and survives every round against every one of those rings together. The instance depends on $p,k$ and works for all cutoffs on the remaining primes.

Conversely, for each prime $p\le d$, it suffices to include some nonzero commutative ring $R$ in which $p$ is a nonunit. Indeed, any successful test maps to one over $\mathbb F_p$. Reduce its weights modulo $pR$. The quotient is nonzero. On the finite $\mathbb F_p$-span of the relevant weights and $1$, choose a linear functional taking $1$ to $1$. It preserves all marginal, zero and fixing equations. Apply the source criterion to a surviving family, then Theorem 1.2. True solutions give point masses over every ring. This proves the characterization for fixed collections of coefficient rings with identity, as a mathematical test. No running time is asserted for infinite collections. The necessity argument uses arity three.

## The entire pruning sequence on affine instances

Take equations over $\mathbb F_p$ with repeated variable names allowed. Fix a level $k$ and a nonempty collection of nonzero commutative test rings with identity. A visible equation is one using at most $k$ distinct names in its argument list. Even a position with coefficient zero counts for visibility.

**Some test ring has $p$ a nonunit.** Project a passing witness to $\mathbb F_p$ as above. Its total mass on every scope is one by marginalization to the empty scope. Assign each variable its mean in the singleton table. On a visible equation's scope the coordinate means coincide with those singleton means. By linearity the equation holds on the means, including repeated names. The means agree with the fixed tuple. Conversely, the projections of each global solution of the visible subsystem survive forever by point masses. Thus round one gives exactly those projections, already stable. At level zero the only tests concern nullary constraints, giving the same conclusion directly.

**Every test ring has $p$ a unit.** The following graph computes one round independently of the ring. Write $A_U$ for the present tuples on scope $U$. Initially these are affine subspaces, possibly empty, and restrictions land in the smaller tables. If any table is empty, normalization is impossible and all tuples are deleted. Otherwise do the following.

1. On each $A_U$ take all affine functions $\ell:A_U\to\mathbb F_p$, identifying functions equal pointwise. Each pair $(U,\ell)$ is a vertex.
2. For each inclusion $V\subset U$ adding one name, join $(V,\ell)$ to $(U,\ell\circ\mathrm{restriction})$ by an undirected edge.
3. A tuple $z\in A_T$ passes exactly when functions on $T$ in the same connected component agree at $z$.

Necessity follows by pushing weights forward along the functions. Adjacent distributions agree, and two distinct point masses cannot be equal over a nonzero ring. For sufficiency, prescribe to a component meeting $T$ the point mass given by evaluation at $z$. Prescribe the uniform mass $1/p$ elsewhere. Constant functions are connected through the empty scope to their constant on $T$. Invertible affine changes of output permute the graph and preserve the set of components meeting $T$. The prescribed distributions therefore transform correctly under every such change of labels.

On a table of dimension $m$, take one function per direction of nonzero linear parts up to scalar, using any origin. Write $\mathcal D$ for these representatives and $M_\ell$ for their prescribed distributions. Set

$$
\mu(x)=p^{-m}\left(1+\sum_{\ell\in\mathcal D}\big(p M_\ell(\ell(x))-1\big)\right).
$$

These are ring weights with no positivity requirement. Each summand has zero total. On a fiber of a chosen direction, every other direction is balanced by linear independence. The fiber has size $p^{m-1}$, so its total weight is exactly the prescribed mass. Relabeling handles every nonconstant function. A point table has an empty sum and weight one.

The formula uniquely recovers any normalized table from its distributions. There are $D_m=1+p+\cdots+p^{m-1}$ directions, with $D_0=0$. For distinct points, the forms taking equal values on them have linear parts vanishing on their difference, hence $D_{m-1}$ directions. Expand the numerator using total mass one. The coefficient of the weight at $x$ is $1-D_m+pD_m=p^m$, and the coefficient at any different point is $1-D_m+pD_{m-1}=0$. This uses no division by $p-1$.

Thus pushing a reconstructed table to any smaller scope yields the prescribed smaller table by uniqueness, even for a nonsurjective restriction. The table on $T$ is the point mass at $z$ by the same argument. This proves sufficiency. The surviving tuples satisfy affine equalities on each scope, and restrictions of a fixed tuple are fixed by the same weights. The hypotheses persist to the next round. All rings in this case consequently agree on every deletion, even when used jointly.

## Six variables where one extra level changes the answer

Orient the six edges of the complete graph on $a<b<c<d$ from smaller to larger. Use an edge variable for each flow. Require outgoing minus incoming flow to be $A=1,B=C=D=0$ at the four respective vertices. Adding the four equations gives $0=1$. Below level three no equation is visible. At level three a test in characteristic $p$ deletes everything immediately.

At level three with $p$ invertible, **every initial tuple remains**. Here is why the graph has no conflict. A scope is free unless it is exactly the three edges at a vertex, called a star. In free scopes a form has a unique expression using only edges with nonzero coefficient, plus a constant. Drop all unused names. A form requiring three edges in a free triple cannot move to another triple. Two-edge expressions on disjoint edges cannot enter a star.

On a star two expressions agree exactly when their difference is a multiple of the star equation, including the constant term. Projection to any pair is full, so distinct expressions on at most one edge cannot be equivalent there. Each pair belongs to at most one star. Consequently paths between different stars must pass through a singleton or a constant. A nonconstant singleton on edge $e$ has just one alternative proper-subset expression per endpoint, on the other two edges at that endpoint. Those two pairs have four edges in their union. A singleton and one alternative coexist only on their common star, where their functions coincide. Two distinct pairs related within a single star also need that entire star to coexist. Constants remain constant. This exhausts the paths and rules out distinct functions on the same scope in one component.

At level four the following chain transports the label of $ab$ to a different label on the same edge.

$$
ab=A-ac-ad=A+C+bc-cd-ad=A+C+D+bc+bd=ab+1.
$$

Each equality holds on a star with at most one extra edge. Relabeling vertices and reversing signs as needed works for every edge. Every nonempty target is therefore removed. The empty target passes the first round at level four by uniform weights on the scopes. Each contains at most one star and dropping a star edge projects onto the full smaller space with constant fiber size. The empty target then fails in round two. At larger levels the same paths already suffice for rejection.

| $p$ | Level | Total tuple counts with $p$ invertible, through stabilization |
|---:|---:|---|
| 2 | 3 | 217 |
| 2 | 4 | 361 → 1 → 0 |
| 3 | 3 | 622 |
| 3 | 4 | 1,189 → 1 → 0 |

## Reproduction and limits

Run `sh audit-dec27/primes141/replay.sh` from the audit root with Elan, Lean 4.34.1 and Python 3.10 or later. The runner compiles against Std in a fresh directory with warnings fatal and compares all 14 [dependency reports](expected.log). [Transport.lean](Transport.lean) checks agreement and relabeling along paths, the fixed-target implication, shift exclusion, the four flow identities over integers and a balance calculation. The displayed identities follow over the field by the same additions and subtractions. [Reconstruction.lean](Reconstruction.lean) checks the finite sums, fiber totals under the stated balance assumptions and integer incidence coefficients. For its fiber lemma the indexing type can be the fiber itself.

[check.py](check.py) independently compares exact elimination on the marginal equations with the graph algorithm on every surviving tuple at every round of 16 examples. It also checks inversion for all point pairs and four choices of masses in dimensions zero through three for $p=2,3,5$. The [finite log](expected-python.log) records the results. These checks use a separate finite implementation. The general geometry, reduction to fields, application to the source definitions and proof for every prime are written arguments.
