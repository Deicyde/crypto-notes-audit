# Note 211 · A smaller all-fields constant

**For every finite field and every $k$-linear form $T$ with $k\ge2$,**
$$
\boxed{\operatorname{prank} T\le16^k\operatorname{arank} T.}
$$
The same argument gives the following additional choices of factor, each multiplying analytic rank.

* Over **all** finite fields, $(64/3)k^{10}\,2^{(1+\sigma)(k-1)}$, with $\sigma<1.659946$.
* Once the field has **at least $k$ elements**, $k^6\,2^k$.

One can take the smallest applicable bound.

This is a written strengthening of [Theorem 1.1 and Proposition 7.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/finish.tex#L41-L54). The [Lean project](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/README.md#L67-L67) gives $2^{56k}$ for the exponential variant. There is no contradiction. We use the [sharp grid coefficient](Grid.md) to reduce the size of field needed, carry the error terms through the actual entropy argument, and change how the multiplication rank in the extension is bounded. No claim of priority is intended.

## 1. Large fields and what the conditioning costs

Use the [map formulation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/prelim.tex#L3-L15), $d=k-1$, $s=2^d$. Write $r$ for analytic rank. Choose
$$
R=4d^2s,\qquad B_i=2R^{d-i}\quad(1\le i\le d),\qquad Q\ge B_1 .
$$
We claim the stronger bound $(4/3)ds\,r$ for the partition rank over any field of this size.

Use the [paper's sweep](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L23-L50) with these new cutoffs. Given the starting zero and all later polynomials, the stage matrix has degree in each variable at most $\delta_i=\sum_{j>i}(B_j-1)< B_i/(R-1)$. Its evaluated mean rank, averaged also over the sweep, is $\rho_i$. Since $Q\ge B_i$, the [grid result](Grid.md) for both evaluations gives the paper's conditional lower bounds with $1+\eta$ replaced by
$$
\lambda=(1-1/(R-1))^{-d}.
$$
Indeed both $1+\delta_i/B_i$ and $1/(1-\delta_i/Q)$ are at most $\lambda^{1/d}$. The bounds apply before information is discarded, so they apply after discarding it too. The remaining stage equations, kernel upper bounds, and Jacobian and Taylor arguments use no other numerical restriction on the degrees or field size.

The [entropy shortfalls](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L54-L64) satisfy $\varphi_d=r$, $\rho_i\le\varphi_i$ and $\varphi_{i-1}\le\lambda\varphi_i$. Put $\rho=\sum_i\rho_i$ and $A=(R-1)/(R-1-d^2)$. Summing the geometric estimates and using Bernoulli's inequality gives
$$
\rho\le dAr,\qquad (\lambda-1)\rho\le(\lambda^d-1)r\le(A-1)r.
$$
Let $J$ be the expected Jacobian rank and $t$ the expected defect. The [deformation count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L74-L113) gives
$$
J\ge\rho,\qquad t\ge0,\qquad
(s-1)(J-\rho)+t\le s(\lambda-1)\rho\le s(A-1)r.
$$
In fact the left side can also include the sum of the conditional jet entropy differences in [the sweep analysis](Sweep.md), by retaining those differences in the first chain rule. Here $s(A-1)\le1/3$.

For the **unchanged** cutoffs of the paper, $R=32d^2s$ and $Q\ge2B_1$. The smaller branch of [the grid calculation](Grid.md) then suffices, with $\lambda=(1-1/R)^{-d}$. Replacing $A$ by $R/(R-d^2)$ in the last display bounds all three losses combined by $s r/(32s-1)\le2r/63$. This is a quantitative refinement of the previous $r/2$ budget in finding 61. The [actual jet discrepancy alone](Sharp.md) can use an asymptotically full share of this sharper budget as the arity grows.

Return to $R=4d^2s$. As in [the finite maximum argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/finish.tex#L3-L15), fix the input and output spaces and choose a nonzero map with largest partition-to-analytic rank ratio $C$. The all-zero case is immediate. We may assume $C\ge1$ since otherwise the claim already holds. The [Taylor decomposition and restriction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L108-L113) give
$$
Cr\le (s-1)J+Ct
\le(s-1)\rho+C s(\lambda-1)\rho
\le d(s-1)Ar+C s(A-1)r .
$$
The middle inequality uses $C\ge1$ and $J\ge\rho$. Rearranging gives
$$
C\le \frac{d(s-1)(R-1)}{R-1-(s+1)d^2}\le\frac43 ds .
$$
For the final inequality the difference after cross multiplication and division by $d$ is $8sd^2-s-3>0$.

## 2. Extension cost by quadratic towers

For any field of size $q$ choose a degree $c$ such that $q^c\ge B_1$. Suppose multiplication of $d$ elements of the extension can be written as a sum of $\mu$ terms, each a fixed extension element times a product of $d$ base-field linear forms, one per input. By [Section 7, Step 1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/finish.tex#L55-L71), extension of scalars costs at most $\mu/c$ in analytic rank. The [return to the base](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/finish.tex#L38-L38) costs at most $c$ in partition rank. Thus it suffices to bound
$$
\frac43 ds\,\mu .
$$
These two comparisons hold at **any** chosen $c$. No irreducibility condition on the original tensor is needed.

Define $q_j=2^{2^j}$. For $a=2^\ell$, multiplication of $d$ inputs in a degree-$a$ extension has a decomposition with at most
$$
P_d(a)=\prod_{j=0}^{\ell-1}
(q_j+1)^{\lfloor d/q_j\rfloor}\bigl(1+(d\bmod q_j)\bigr)
$$
terms. Take $\ell$ successive quadratic extensions. At step $j$ the lower field has at least $q_j$ elements. Represent each argument of the quadratic extension by a polynomial of degree at most one. A group of $b\le q_j$ arguments costs $b+1$ terms. Evaluate the product at $b$ distinct lower-field points and also take its coefficient of degree $b$, the product of the leading coefficients of the linear representatives, allowing zero. These data recover the polynomial by interpolation and hence recover the extension element linearly. Split the $d$ inputs into full groups of $q_j$ and a possible final group. Multiplying out gives the factor displayed above because the groups use disjoint arguments.

The costs of consecutive steps multiply. Each term at the upper step uses a product of $d$ linear images in the intermediate field. Expand that product at the lower step and compose the linear maps. The fixed factors in each expansion become part of the new output coefficient.

## 3. Interpolate using whole orbits

Take $d\ge2$ and put $c=\lceil\log_2 B_1\rceil$, $D=d(c-1)+1$. Since $d^2\le2^{d+1}$ we have
$$
c\le1+(d-1)(2d+3)\le2(d+1)^2,\qquad D\le2d(d+1)^2.
$$
For any power of two $a\ge2$ with $q^a-q^{a/2}\ge D$,
$$
\mu\le \lceil D/a\rceil\,P_d(a).
$$
Indeed represent each input to the degree-$c$ extension by a polynomial of degree less than $c$ over the base field. Their product of degree below $D$ is determined by $D$ distinct evaluations in the degree-$a$ extension. A full orbit under the $q$-power Frobenius supplies $a$ evaluations at the cost of one, since the coefficients are in the base field. All other values in that orbit are base-field linear functions of the first. As $a$ is a power of two, every orbit shorter than $a$ lies in the degree-$a/2$ subfield. There are $q^a-q^{a/2}$ full-orbit elements. This suffices, since their number is divisible by $a$. Interpolation on the image of these data, followed by reduction modulo the defining polynomial of the degree-$c$ extension, is base-field linear. The two extension fields need not be nested.

**When $q\ge k$**, take $a=4$. Then $q^4-q^2\ge 2d(d+1)^2\ge D$. Both quadratic stages have at least $d$ field elements available, so each costs only $d+1$ terms by one group of $d$ factors. It follows that $\mu\le\lceil D/4\rceil(d+1)^2\le d(d+1)^4$. Section 2 now gives the claimed $k^6\,2^k$ factor.

## 4. A bound uniform in the field

Write $\sigma=\sum_{j\ge0}\log_2(q_j+1)/q_j$. The product of the last-group factors in $P_d(a)$ is at most $\prod_{j<\ell}q_j=2^{a-1}$. Thus
$$
P_d(a)\le2^{a-1}2^{\sigma d}.
$$
For completeness $\sigma<1.659946$. The [exact arithmetic](constants.py) bounds the first five logarithms via
$\log(1+1/q)=2\sum_{i\ge0}z^{2i+1}/(2i+1)$ with $z=1/(2q+1)$. Use twelve terms, bounding the tail by $2z^{25}/(25(1-z^2))$, and only the lower sum for $\log 2$. For $j\ge5$ the terms are at most $(2^j+1)/2^{2^j}$, decreasing by a factor of at least two. Their sum is at most $66/2^{32}$.

Choose the least power of two $a\ge\log_2(2D)$. Then $a\ge2$ and $2D\le2^a<(2D)^2$. Consequently $q^a-q^{a/2}\ge2^{a-1}\ge D$ and Section 3 gives
$$
\mu\le2D^3\,2^{\sigma d},\qquad
\frac43 ds\,\mu\le\frac{64}3 (d+1)^{10}\,2^{(1+\sigma)d}.
$$
For $2^v\le d<2^{v+1}$ with $v\ge6$, the log to base two of the polynomial prefactor is below $5+10(v+1)<(4/3)2^v$. The latter inequality holds at six and the left side grows by a factor less than two thereafter. Since $\sigma<5/3$, this proves the $16^k$ bound for $d\ge64$.

## 5. The remaining arities

For $2\le d\le63$ choose the least $a$ in $\{8,16,32\}$ with $2^a-2^{a/2}\ge D$ and apply Section 3.

The following are finite integer comparisons. [The checker](constants.py) evaluates the formulas for each $d$ and compares $4d\,2^d\lceil D/a\rceil P_d(a)$ to $3\cdot16^{d+1}$ by cross multiplication.

| $a$ | $d$ | Largest ratio attained at | Upper bound on that ratio |
|---|---|---|---|
| 8 | 2–5 | 5 | $3375/8192$ |
| 16 | 6–36 | 6 | $496125/524288$ |
| 32 | 37–63 | 37 | $1/10^6$ |

For $d=1$ the two ranks of a bilinear form are equal. This completes the bound in every arity.

## Verification

[The standalone Lean certificate](Constants.lean) verifies all 62 small-arity comparisons by kernel reduction without axioms. It also proves the dyadic inequality and $d^2\le2^{d+1}$. The Python checker independently evaluates the finite inequalities, bounds the logarithm series with rational arithmetic, and tests a small quadratic extension. Compare the [Lean output](Lean.log) and [Python output](constants.log) using

```sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DwarningAsError=true Constants.lean | diff -u Lean.log -
python3 -B constants.py | diff -u constants.log -
```

The linear algebra, probability, field-extension arguments and deductions for arbitrary arities are written proofs. The checks do not rebuild the upstream project.
