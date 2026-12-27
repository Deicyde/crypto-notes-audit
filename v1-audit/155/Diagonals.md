# Note 155 · Which part of the determinant argument needs the exact output?

**At order four, two rows of the proof's matrix give different determinant values but identical yes answers for every diagonal.** One of the minors used in the proof separates them. No combination of products of those yes answers can recover it, however many factors are allowed. The loss grows exponentially in the number of matrix entries for both the determinant and permanent over the rationals.

**Theorems 1.2 and 7.1 survive this check.** The [paper][paper] and [Lean statement][bool] require exact values on Boolean matrices. The [algebraic theorem][abp] implies this premise by [evaluation][eval]. The [arithmetic minimum][ap] from [finding 67](README.md) asks only whether the [path sum][sum] is nonzero. This distinction matters even on finite input sets where the minimum is attained. The zero-or-one indicator itself is a legitimate output, since a [decision tree][tree] can give exactly one accepting path on each yes input.

## The step we tested

Let $k=2h$, and let $B,C$ be binary $h$ by $h$ matrices. Consider these rows of the [product matrix][matrix], with a column for every ordered list of $s$ binary diagonals.

$$
 X=\begin{pmatrix}0&B\\C&0\end{pmatrix},\qquad
 M_s(F)_{X,(y^1,\ldots,y^s)}
   =\prod_{j=1}^s F(X+\operatorname{diag} y^j).
$$

Take $g$ to be determinant or permanent. For each subset $S$ of the positions in $B$, collect its cells by ordinary diagonal. Write $I_d=\{i:(i,i+d)\in S\}$ and $J_d=I_d+d$. The [four steps of the proof][steps] use

$$
 \phi_S(B,C)=\prod_{|d|<h} g(B[I_d,J_d])\,g(C[J_d,I_d]).
$$

An empty minor is one. By [inversion on the diagonal bits][minor], each principal minor of $X$ is a linear combination of values with different diagonals. For $s=2h-1$, each $\phi_S$ is therefore in the column space for $F=g$, up to a fixed sign. Lean [proves independence][ind] and [applies the column-space argument][apply] with an explicit equality for every program output.

Now put $F=\mathbf1_{\{g\ne0\}}$. Restrict to any collection of rows for which **every diagonal completion has nonzero value**. Every column of $M_s(F)$ restricts to the constant one for every $s\ge1$. If the evaluations of the $\phi_S$ have rank $R$ on the collection, at least $R-1$ independent directions in their span are missing from the indicator column space. Indeed, restriction followed by quotienting out constants kills that entire column space and has rank at least $R-1$ on the span. This holds even if we combine all product lengths.

## The first collision for the determinant

Number the diagonal bits from zero. Take $t=0,1$ and

$$
 B_t=\begin{pmatrix}1&1-t\\t&1\end{pmatrix},
 \qquad C=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$

Expansion gives $-1-y_{1-t}y_{2+t}+y_0y_1y_2y_3$, always $-1$ or $-2$. Both rows always answer yes, including in odd characteristic. Yet the singleton product $B_{0,1}C_{1,0}=1-t$ takes different values.

We enumerated **all** zero-diagonal binary matrices through order four over the rationals, allowing arbitrary off-diagonal entries. Each exact row records the determinants for all diagonal choices, and its pattern records which are nonzero.

| Order | Distinct exact rows | Distinct patterns |
|---|---:|---:|
| 1 | 1 | 1 |
| 2 | 2 | 2 |
| 3 | 15 | 15 |
| 4 | 744 | 655 |

This establishes minimality for loss of row identification. It says nothing about the first failure of linear recovery at a specified product length.

## A rank certificate on symmetric rows

Set $C=B^\top$. Over the rationals the square matrix of evaluations of all $\phi_S$ on all binary $B$ has **odd integer determinant**. To prove this, reduce the entries modulo two. Each pair of equal minors then contributes just one copy of its determinant, since the permanent agrees with it modulo two and each binary value equals its square.

Order the variables row by row and use graded lexicographic order. The increasing matching in each selected minor leads, since it gives the first available column to each successive row. The resulting product has leading monomial exactly the product of the entries in $S$. Distinct diagonals use disjoint cells for these leading terms. Reducing positive powers to first powers preserves that monomial and lowers the degree of each term with a repeated variable. Thus the multilinear leading monomials are distinct. Multilinear polynomials are determined by their values on the Boolean cube, by taking differences one variable at a time. This gives invertibility modulo two and proves the claim.

Consequently **every subset of these rows is independent** over the rationals. We can also vary only a leading $r$ by $r$ block $A$ of $B$ and use just the $S$ contained in that block. Those products depend solely on $A$, so the same conclusion holds for any collection of distinct $A$.

## Permanent over the rationals

Whenever $B$ has a perfect matching, the two halves give a permutation in $X$ that survives every diagonal choice. The permanent stays positive. Write $P_h$ for the number of such $B$. The rank certificate gives $R=P_h$. In fact $P_h=(1-o(1))2^{h^2}$. By Hall's theorem, failure requires some $j$ rows to have all neighbors inside $j-1$ columns. The failure probability is at most

$$
 \sum_{j=1}^h \binom hj\binom h{j-1}2^{-j(h-j+1)}.
$$

The summands are symmetric under $j\mapsto h+1-j$. On the smaller half each is bounded by $(h^2 2^{-h/2})^j$, whose sum tends to zero.

For $h\ge2$, **each individual nonempty $S$ fails the indicator test**. All products are positive on the all-ones halves. If any selected minor has order between one and $h-1$, choose a permutation matrix taking its selected rows to a different set of columns. That factor vanishes. The only remaining nonempty case selects exactly the whole main diagonal. The product there is $(h!)^2$ on the all-ones halves and one on a permutation.

Allowing the two halves to vary independently gives full rank 16 and 512 on matched pairs at $h=2,3$. We leave the stronger full-rank claim open in general. A simple attempt to fix a matching in each half and order all other variables first has a limitation. If two fixed entries lie on one increasing diagonal, the corresponding two-by-two minor has a constant diagonal term and a competing term with two free variables. The argument for symmetric rows avoids imposing any such ordering.

## Determinant over the rationals

A perfect matching alone cannot prevent cancellation. We instead construct a large family where every diagonal perturbation has norm too small to make the matrix singular.

Let $q=2^a\ge256$, $r=q-1$, $h=2r$ and $k=4r$. Index a binary $r$ by $r$ matrix $H$ by the nonzero binary vectors of length $a$, with entries the dot products modulo two. For the following norm estimates use real arithmetic and the Euclidean operator norm. Each row has $q/2$ ones, and distinct rows overlap in $q/4$ places by independence of the two linear forms. Hence, with $J$ the all-ones matrix,

$$
 H=H^\top,\qquad H^2=q(I+J)/4,\qquad
 \|H^{-1}\|\le2/\sqrt q,\qquad H^{-1}\mathbf1=(2/q)\mathbf1.
$$

For binary $A$ of order $r$ put

$$
 B=\begin{pmatrix}A&H\\H&0\end{pmatrix},\qquad C=B^\top,\qquad
 B^{-1}=\begin{pmatrix}0&H^{-1}\\H^{-1}&-H^{-1}AH^{-1}\end{pmatrix}.
$$

Writing $E=2A-J$ and separating the constant term gives

$$
 \|X^{-1}\|=\|B^{-1}\|\le 2/\sqrt q+2r/q^2+2\|E\|/q.
$$

When $\|E\|\le3q/8$ the right side is strictly below one. A nonzero vector in the kernel of $X+\operatorname{diag}y$ would equal its image under $-X^{-1}\operatorname{diag}y$, a strict contraction. This proves nonvanishing for all binary diagonals.

For uniformly random $A$, the entries of $E$ are independent uniform signs. In the sum of squared inner products of its rows, each diagonal contributes $r^2$ and each off-diagonal has expectation $r$. Thus

$$
 \mathbb E\|E\|^4\le \mathbb E\operatorname{tr}((EE^\top)^2)
 =2r^3-r^2.
$$

Markov's inequality bounds the exceptional fraction by $(2r^3-r^2)/(3q/8)^4<8192/(81q)<1/2$. The leading-block certificate now gives at least

$$
 \left(1-\frac{8192}{81q}\right)2^{k^2/16}-1
$$

missing independent directions for this infinite sequence of orders.

## Limits and replay

These are lower bounds on the loss of the **specified minor functions**. Other rows and columns could still supply a large rank for the indicator. We have no separation of minimum program sizes. Over the two-element field the only nonzero value is one, so this distinction disappears. The [separate bound for graph predicates][graph] uses [a unique-path construction][unique] that works with nonzero tests. It also survives.

The [finite checker](diagonal.py) enumerates the collision data by the permutation formula, checks the two witnesses, computes ranks modulo two for $h=2,3$, checks the fourth moment for $r=1,2,3$ and verifies the full Gram matrices and inequalities at $q=256,512,1024$. The general arguments above are written proofs. Compare the [output](diagonal.log) with Python 3.10 or later.

~~~sh
python3 -B diagonal.py | diff -u diagonal.log -
~~~

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/determinant.tex#L3-L9
[steps]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/determinant.tex#L13-L27
[bool]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L126-L131
[abp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L35-L39
[eval]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Determinant.lean#L144-L163
[ap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L135-L139
[sum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L93-L100
[tree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Constructions/EveryFunction.lean#L9-L22
[matrix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Method.lean#L40-L45
[minor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Determinant.lean#L26-L43
[ind]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Determinant.lean#L71-L85
[apply]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Determinant.lean#L88-L108
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L142-L147
[unique]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/graphs.tex#L89-L99
