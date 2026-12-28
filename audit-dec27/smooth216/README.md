# Note 216 · Label disagreements and the bisection bound

**The change in the probability of any event on the radius-300 label ball is less than $2^{-672}$.** Under the [same-input comparison](../tree216/README.md), the probability of some label changing in that ball exceeds $2^{-160}$. Both statements hold for the published truncation at $2^{18}$ terms.

This distinction matters to [Theorem 1.1][intro]. Its proof uses probabilities of events. Keeping the 241 message rounds and taking just **48,000 terms** in the same field recursion still gives the required cut and bias bounds. For this shorter rule the source's transfer estimate proves the $0.1202N$ bisection bound for $N\ge 2^{96518}$. The [earlier variance argument](../scale216/README.md#a-smaller-sufficient-order-for-the-unchanged-rule) then gives **$N\ge 2^{48273}$**. These are sufficient sizes. The [pinned theorem][statement] uses $N\ge 2^{525000}$ and stands as written.

## What changes between the two comparisons?

Let $Y^{(n)}$ be the vector of real field values before thresholding on the ball $B_r$ about a fixed vertex, and let $Y$ use the full series. Write $M=3\cdot2^r-2$ for the [number of vertices][balls]. The [parameters and recursion][def] are

$$
\tau=3/64,\qquad \sigma=1/8,\qquad q=1-\tau^2=4087/4096,\qquad \beta=\sqrt{q/2}.
$$

At each vertex $x$, add $\sigma Z_x$ to the sum of the three incoming branch fields. A tail vertex $w\ne x$ contributes through the arc starting at $w$ and pointing toward $x$. At distance $l$ from $x$ the coefficient is $\tau\beta^{l-1}$. The $n$-term version keeps $1\le l\le n$. This follows by expanding the two predecessors at every step of the [paper's series][series] or the [Lean partial sums][field]. Different oriented arcs have independent standard Gaussian inputs. The [vertex inputs][sites] are independent of one another and of all arcs. At each $x$, the terms beyond distance $m$ therefore have total variance

$$
\sum_{l>m}3\cdot2^{l-1}\tau^2\beta^{2(l-1)}=3q^m,
$$

consistent with the [single-branch remainder law][remainder]. Each finite vector is centered Gaussian. This remains true in the limit because every linear combination converges in mean square.

The [first truncation lemma][trunc] compares the two label arrays on the **same** Gaussian sample. The [second lemma][application] compares probabilities of a specified event on colors after $k$ rounds, under the condition that the event's color radius plus $k$ is at most 300. As a check, the [earlier strict bounds](../tree216/README.md) on a label mismatch, in units of $2^{-160}$, are below $0.804$ at radius 254 and above $1.007$ at 255. Thus the error in the first lemma cannot be lowered to $2^{-160}$. The paper [only needs a comparison at one edge][paper-end] and the two actual Lean calls need label radii [242 for the edge][edge] and [247 for the appendix][appendix].

For probability comparisons take total variation, the supremum of absolute probability differences over measurable events. Thresholding the fields and applying any fixed deterministic function of the resulting labels cannot increase it. By [color locality][local], every event in the second lemma is such a function of the finite array. This covers arbitrary events on those colors because there are only finitely many possible patterns. It gives no corresponding bound on samplewise differences when the Gaussian inputs are fixed to agree.

## A first proof by retaining common arc variables

For $n\ge 2r$ keep in a common vector $H$ just the contributions of arc variables whose owners are within $n-r$ of the ball center. These have identical coefficients in both models, since the owners are within distance $n$ of every site being evaluated. Each other owner lies farther than $n-2r$ from each site. Thus the two laws have forms

$$
H+\sigma Z+W_1,\qquad H+\sigma Z+W_2,\qquad
\mathbb E\|W_i\|^2\le 3 M q^{n-2r}.
$$

In either expression $H,Z,W_i$ are independent. Each $W_i$ is symmetric about zero. Its own coordinates can be correlated, and there is no requirement on the dependence between $W_1$ and $W_2$.

If $p$ is the density of $\sigma Z$, its second directional derivative in a unit direction has $L^1$ norm $\mathbb E|G^2-1|/\sigma^2\le2/\sigma^2$ for a standard normal $G$. For a fixed displacement $w$, average $p(\cdot+w)$ and $p(\cdot-w)$. The first-order terms cancel. Taylor's integral remainder, with weight $1-t$ on $[0,1]$, bounds the $L^1$ distance of this average from $p$ by $\|w\|^2/\sigma^2$. Average over $W_i$, use symmetry and halve to pass to total variation. Adding the independent $H$ cannot increase the distance. Comparing both laws to $H+\sigma Z$ gives

$$
d_{\mathrm{TV}}(Y,Y^{(n)})\le 3 M q^{n-2r}/\sigma^2 < 2^{-519}
\quad (n=2^{18},\ r=300).
$$

[Lean checks the distance implications and the last inequality](Smooth.lean#L12-L19). This already separates the two guarantees at the full radius.

## A sharper bound using the tree distances

Write $\Delta=\operatorname{Cov}(Y)-\operatorname{Cov}(Y^{(n)})$. For $x,y$ at distance $d$, a shared arc must point toward the path from $x$ to $y$ from outside it. An arc on the path would have to point both ways. At the path vertex $j$ steps from $x$, there are $c_j=1+\mathbf1_{j=0}+\mathbf1_{j=d}$ branches off the path. This includes the case $x=y$. The counts add to $d+3$. The list in [Smooth.lean](Smooth.lean#L26-L40) puts both endpoints first to check this sum. The covariance formula below uses path order.

For each branch there are $2^{k-1}$ possible tails at distance $k\ge1$ from the path. Their two coefficients have product $\tau^2\beta^{2(k-1)+d}$. Both coefficients are retained exactly when $k+\max(j,d-j)\le n$. The independent vertex noise contributes equally in both models. Summing the missing part of the geometric series gives

$$
\Delta_{xy}=\beta^d\sum_{j=0}^d c_j q^{(n-\max(j,d-j))_+}
\ \le\ (d+3)q^n(2q)^{-d/2}.
$$

Here $z_+=\max(z,0)$. The bound uses $\beta/q=1/\sqrt{2q}$. This counts every shared arc omitted at **either** end. Subtracting the two tail variables alone would miss mixed terms. [Index arithmetic](Smooth.lean#L21-L40).

The number of **ordered** pairs in $B_r$ at distance $d$ is at most $6\cdot 2^{r+\lfloor d/2\rfloor}$. To see this, root the tree at the center.

* For $d=0$ use $M$. For $d=2h>0$ the middle vertex lies within radius $r-h$. At least one half-path goes away from the root for all $h$ steps, since only one first step can go toward the root. There are at most $6\cdot 2^{2h-2}$ choices per middle vertex, using distinct first steps.
* For $d=2h+1$ the deeper end of the middle edge lies within radius $r-h$. Its half-path continues away from the root. There are at most $|B_{r-h}|-1$ such edges, with two orders and at most $2^h$ choices on either side once the edge is fixed.

The [pair-count inequalities](Smooth.lean#L42-L61) and $1/(\sqrt2 q)<5/7$ give the following bound in Frobenius norm, the square root of the sum of squared entries.

$$
\|\Delta\|_F^2
\le 6\cdot 2^r q^{2n}\sum_{d=0}^{2r}(d+3)^2 (5/7)^d
\le 819\cdot 2^r q^{2n}.
$$

The sum is at most $273/2$. Indeed $T(d)=7(d^2+11d+39)$ satisfies $T(d)=2(d+3)^2+(5/7)T(d+1)$ and is positive. [Lean checks the telescoping identity for every finite cutoff](Smooth.lean#L63-L96).

### Comparing the Gaussian densities

Interpolate the covariance matrices by $\Sigma_t=\operatorname{Cov}(Y^{(n)})+t\Delta$, $0\le t\le1$. Both endpoints dominate $\sigma^2 I$, so every $\Sigma_t$ does too. There is no need to assume $\Delta$ positive semidefinite.

Let $p_t$ be the centered normal density of covariance $\Sigma_t$, $A_t=\Sigma_t^{-1/2}\Delta\Sigma_t^{-1/2}$ and $z=\Sigma_t^{-1/2}x$. Differentiating the determinant factor and the exponent gives

$$
\partial_t p_t(x)=\tfrac12 p_t(x)\left(z^\top A_tz-\operatorname{tr}A_t\right).
$$

Under $p_t$, $z$ is standard normal. Orthogonally diagonalizing $A_t$ gives a centered sum of independent multiples of $G_i^2-1$, each of variance two before scaling. Its variance is $2\|A_t\|_F^2$. By Cauchy–Schwarz, the fundamental theorem of calculus and integration of the absolute derivative,

$$
d_{\mathrm{TV}}(Y,Y^{(n)})
\le \tfrac12\int_0^1\|\partial_t p_t\|_1\,dt
\le \frac{\|\Delta\|_F}{2\sqrt2\,\sigma^2}
\le 23\|\Delta\|_F.
$$

The middle inequality uses $\|\Sigma_t^{-1/2}\|_{\mathrm{op}}\le1/\sigma$ on both sides of $\Delta$. For the two cases below, [integer comparisons](Smooth.lean#L95-L99) give

| Label radius $r$ | Terms $n$ | Upper estimate $23\cdot 2^{(r+10)/2}q^n$ |
| ---: | ---: | ---: |
| 300 | 262,144 | $<2^{-672}$ |
| 242 | 48,000 | $<3\cdot10^{-7}$ |

## Returning to Theorem 1.1

The [four certified lower bounds][run] concern the **full** series after 241 rounds. They imply a cut probability at most $1-0.4599418-0.4599386=0.0801196$ and absolute bias at most $0.0000024$. Apply the second row to the event of a cut directly. It is one event, so the error is paid once. Apply it separately to the red marginal. The rule `minSumRule 48000 241` therefore satisfies

$$
\nu<0.0801199,\qquad \varepsilon<0.0000027,\qquad R=48000+241=48241,
$$

where $R$ is a valid [locality radius][local]. These meet the [Proposition 7.1 limits][good] with room to spare. This argument uses the source's rounded probabilities and does not rely on recovering the stronger decimals in the paper.

1. The source's [transfer corollary][cor] applies with $k=16$ because $3\nu/2+\varepsilon+2^{-16}<0.1202$. It suffices to have $N\ge2^{2(R+16+2)}=2^{96518}$.
2. As in [the earlier variance proof](../scale216/README.md), apply the [transfer lemma][transfer] to a cubic multigraph. Each of the independent uniforms influences at most $b=3\cdot2^R$ vertex colors by the [ball bound][ballgraph]. For the red count $X$, expose the uniforms in order. Each increment of the conditional expectation of $X$ is a sum of at most $b$ nonzero increments for the individual red indicators. An indicator ignoring the newly revealed uniform has zero increment, by independence. Cauchy–Schwarz and orthogonality of successive increments give $\operatorname{Var}(X)\le b\sum_v\operatorname{Var}(\mathbf1_{v\text{ red}})\le bN/4$. Consequently $\mathbb E|X-N/2|\le\varepsilon N+\sqrt{bN}/2$. The expected cut is at most $3\nu N/2$. The [rebalancing lemma][rebalance] gives a bisection with cut per vertex at most

$$
3\nu/2+\varepsilon+\sqrt{b/N}/2+2/N.
$$

For $N\ge2^{R+32}=2^{48273}$, the last two terms are less than $0.000014$ and $0.0000001$ respectively. The total is less than $0.1202$. [Exact checks of both margins](Smooth.lean#L101-L115).

Only the shorter rule is used for the smaller sufficient orders. Neither argument claims optimality, a change to the original Lean statement, or a shorter radius for the appendix's joint selection construction.

## Reproduction and limits

With Lean 4.34.1 and Python 3.10 or later run the [script](replay.sh) here.

~~~sh
sh replay.sh > run.log
cmp run.log verified.log
~~~

[Smooth.lean](Smooth.lean) checks the distance and exponent arithmetic, the bounds given the midpoint counts, a finite sum for arbitrary cutoff, and the numerical comparisons. The [17 reports](expected.log) use only standard Lean foundations or no axioms. [check.py](check.py) independently expands the arc recursion on reduced words and compares 4,356 covariances after dividing out $\beta^d$. It also counts 780,333 ordered pairs through radius eight and checks the numerical enclosures with integers and fractions. See [the numerical output](check.log) and [combined replay](verified.log).

The tree decomposition, probability arguments, correspondence to the source and bisection deductions are written mathematics. The runner uses Std and the Python standard library. It does not rebuild the upstream computation of the four ideal-event bounds.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/intro.tex#L12-L14
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L9-L19
[balls]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Background/Balls.lean#L90-L98
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Definition.lean#L16-L55
[series]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L14-L41
[field]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Field.lean#L17-L46
[sites]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Definitions.lean#L23-L55
[remainder]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Field.lean#L107-L137
[trunc]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Truncation.lean#L81-L100
[application]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Truncation.lean#L102-L113
[paper-end]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L150-L154
[edge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule.lean#L44-L57
[appendix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Clusters/Probability.lean#L38-L51
[local]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Local.lean#L118-L145
[run]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run.lean#L55-L77
[good]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L72-L78
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L104-L121
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L23-L30
[ballgraph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Balance.lean#L27-L33
[rebalance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L42-L60
