# Note 211 · The exact loss in the grid lemma

**The best coefficient can be calculated for every degree cutoff in the paper.** This settles the missing cases in finding 56 even for the intermediate count of polynomial solutions. It also locates precisely where the [Lean product estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L82-L104) would become false without its size hypothesis. The [main theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/intro.tex#L9-L25) survives. The sharper estimate actually improves its constants in [the application](Exponent.md).

Let $K$ have $Q$ elements. Use $d\ge1$ variables, even $2\le B\le Q$ and an integer $0\le\delta<Q$. Let $L$ be any polynomial matrix with $n$ columns, of degree at most $\delta$ **in each variable**. Write $N_B$ for its kernel on polynomial vectors of degree below $B$ in each variable. Let $\rho$ be the mean rank of $L(\alpha)$ at a uniform field point. For jets, substitute $\alpha+e$ with $e_i^2=0$ and keep all $2^d$ square-free coefficients. These are [the two evaluations in Lemma 5.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/solutions.tex#L19-L29).

The smallest universal coefficient $C$ in **each** of the following three inequalities is the same.

$$
\frac{\dim N_B}{B^d}\ge n-C\rho,\qquad
\mathbb E\dim N_B(\alpha)\ge n-C\rho,\qquad
\frac{\mathbb E\dim N_B(\alpha+e)}{2^d}\ge n-C\rho.
$$

It is
$$
\boxed{C=\max\left\{1+\frac{\delta}{B},\,\frac Q{Q-\delta}\right\}^{d}.}
$$

The matrix size may vary. One extremizer for each parameter tuple realizes all three equalities simultaneously. Appending any number of zero columns gives examples with positive right-hand side.

## 1. Count at a smaller cutoff without losing the large space

Let $P_b$ be the vector space of products $Lf$ for inputs of degree below $b$ in each variable, **as polynomials**. We claim that $\dim P_b/b^d$ is nonincreasing in $b$.

Allow the cutoff in one variable $t$ to vary, with the other cutoffs fixed. With $V$ the image for $t$-independent inputs, the image at length $j$ is
$$
W_j=V+tV+\cdots+t^{j-1}V,\qquad W_0=0.
$$
Multiplication by $t$ maps $W_j/W_{j-1}$ onto $W_{j+1}/W_j$ because $W_{j+1}=V+tW_j$ and $V\subseteq W_j$ for $j\ge1$. Thus the increments in dimension are nonincreasing, and so are their averages $\dim W_j/j$. Increase each side of the box in turn to obtain the claim.

Take $b=\min(B,Q-\delta)$. The [product-grid argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L84-L105) gives $\dim P_b\le(b+\delta)^d\rho$. In detail, every product has degree below $b+\delta$ in each variable. It is determined by a translated grid with that many values per axis. At each point the possible outputs have dimension at most the rank there. Average over all translations of the grid. Therefore
$$
\frac{\dim P_B}{B^d}\le\frac{\dim P_b}{b^d}
\le(1+\delta/b)^d\rho=C\rho .
$$
Rank-nullity gives the result at the original cutoff $B$. The two [interpolation arguments at side lengths $B$ and $B/2$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/solutions.tex#L41-L47) now give the point and jet estimates. Ordinary interpolation determines the vector on the first grid. For the second, univariate values and first derivatives determine a polynomial of degree below $B$ on $B/2$ points, since a double zero costs two degrees even in positive characteristic. Tensor these maps across the variables. In both cases averaging over all translations gives the stated inequality.

In the [paper's regime](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/solutions.tex#L24-L38), $4d\delta\le\eta B$ with $0<\eta\le1$. Hence
$$
C\le(1-\delta/B)^{-d}\le\frac1{1-d\delta/B}\le\frac1{1-\eta/4}\le1+\eta/3.
$$
The authors ask only for $1+\eta$. The previous smaller-grid repair established both final conclusions. The quotient argument above recovers the dimension estimate at $B$ itself and gives its optimal factor.

## 2. Why no better coefficient works

**If $B+\delta\ge Q$**, take one column and one row with entry
$$
\prod_{i=1}^d\prod_{a\in A}(t_i-a),\qquad |A|=\delta .
$$
The polynomial kernel is zero. The mean rank is $(1-\delta/Q)^d$. This forces $C\ge(Q/(Q-\delta))^d$. In particular the stronger product inequality $\dim P_B\le(B+\delta)^d\rho$ genuinely fails whenever $B+\delta>Q$. For $Q=B=4$, $d=\delta=1$, multiplication by $t$ has image dimension four, while that proposed bound gives only $15/4$.

**If $B+\delta\le Q$**, let $m=B+\delta$ and choose $m$ distinct field points $a_0,\ldots,a_{m-1}$. In one variable use the $B$-by-$m$ matrix with column $j$
$$
(1,a_j,\ldots,a_j^{B-1})^{\mathsf T}
\prod_{\ell=0}^{\delta-1}(t-a_{j+\ell}),
$$
with subscripts modulo $m$. At a chosen point precisely $\delta$ columns vanish. The remaining $B$ are independent by the Vandermonde determinant. Elsewhere none vanish, so the rank is always $B$.

In $d$ variables take the tensor product of these matrices, one per variable. The rank is always $B^d$. At each grid point the surviving columns form a basis. If $Lf=0$, each coordinate $f_J$ therefore vanishes on every grid point where its own column survives. For that fixed column these points form a Cartesian product of $B$ elements per axis. Interpolation gives $f_J=0$ identically. Thus $n=m^d$ and the kernel is zero, forcing $C\ge(m/B)^d$.

Both examples also prove sharpness for the dimension count at odd $B$. If $\delta\ge Q$, even the scalar $t_1^Q-t_1$ has zero evaluated rank everywhere but trivial polynomial kernel, so no finite coefficient can work.

## 3. Can the extremizers occur in the authors' experiment?

Yes, for **every** stage and the actual degree cap at that stage, allowing the tensor and dimensions to vary. In [the paper's notation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L14-L35), fix $i$, $B=B_i$, and $\delta=\sum_{j>i}(B_j-1)$. Then $B+\delta\le Q$. Take any target matrix $L$ with this per-variable degree bound.

For each $j>i$ give the $j$-th argument coordinates indexed by the monomials of degree below $B_j$ in each variable. Factor every monomial of $L$ as a product of one such monomial per later argument. This is possible by distributing its exponent in each variable separately among the capacities $B_j-1$. Replace these factors by the corresponding coordinates of the later arguments. The resulting matrix is multilinear in those arguments. Multiply it into the $i$-th vector and multiply the result by the first coordinate of each earlier vector. This defines the desired $d$-linear map, with the empty product equal to one.

Choose a starting point with $u_i=0$ and the selected earlier coordinates equal to one. This is a zero of the map and thus has positive probability. Each [later step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L35-L45) is unconstrained since it still has $u_i=0$. The later polynomial vectors can therefore equal their lists of monomials, an event of positive probability. The stage-$i$ matrix is then exactly $L$. Zero padding to [a common dimension](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/README.md#L65-L66) adds free input coordinates, contributing their full share to all three dimensions.

Taking the matrix extremizer proves sharpness **uniformly over supported histories** before averaging over the random tail, with the field point still uniform. A [separate argument](Sharp.md) proves optimality after averaging over histories as well. The rank in the conclusion cannot simply be measured separately at each point. In a nonfinal stage the same construction permits the one-entry matrix $t_1$. Its polynomial kernel is zero, but its rank at every point with first coordinate zero is also zero. A pointwise lower bound using that rank would require all values to be available.

## Verification

Run `python3 -B grid.py` and compare [grid.log](grid.log). [The checker](grid.py) constructs both types of matrices, computes the ranks on the entire field and independently builds the polynomial coefficient map. It also tests the decreasing dimension ratios on small arbitrary matrices. The proof for all parameters is written mathematics. No upstream Lean file is changed.
