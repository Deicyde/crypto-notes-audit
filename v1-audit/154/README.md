# Note 154 · What if the program only returns prices?

**The exponential lower bound survives.** The [overview][overview] describes putting costs in the objective of a fixed semidefinite program. The [paper][paper] and [formal theorem][main] require an exact projection onto the perfect matching polytope. That leaves a question. Could a smaller program return the right minimum prices without representing the matchings, perhaps by approaching an infimum it never attains?

For sufficiently large even $N$, the answer is **no**, even with any fixed additive error on prices in $\{0,1,2\}$. It is enough to test each of the two price menus $\{0,1\}$ and $\{1,2\}$ separately. This concerns one fixed feasible region with the stated costs in a linear objective. It places no restriction on combinatorial algorithms or on procedures that change the constraints with the prices.

## From approximate prices to a set containing every matching

Let $K$ be the [affine image][def] of an SDP of order $r$ on the edge coordinates of $K_N$. Suppose for every ternary price vector $c$ that

$$
\left|\inf_{x\in K} c\cdot x-\min_{W\text{ perfect}}c(W)\right|\le\eta,
\qquad c(W)=\sum_{e\in W}c_e.
$$

The coordinates of $x$ can be signed. Neither boundedness nor closedness of $K$ is assumed. Free variables outside the matrix do not change the result. Testing a price of one on just one edge bounds each output coordinate below. Apply the [free-variable lemma][free] to $-K$, which is coordinatewise bounded above, then negate its output. This uses the lemma’s actual one-sided hypothesis. For every sufficiently large even $m$ and integer $t>5\eta$ with $tm\le N$, we obtain for the same $b>0$ as in the [odd-set bound][odd]

$$
\boxed{r\ge (1-5\eta/t)2^{bm}-3m-2.}
$$

Taking $t=\max(1,\lceil10\eta\rceil)$ and $m=2\lfloor N/(2t)\rfloor$ gives size $2^{\Omega(N/(1+\eta))}$ whenever $N/(1+\eta)$ tends to infinity.

### 1. A price test that controls every positive error at once

Fix a perfect matching $W$. Let $b_W$ cost one on $W$ and two elsewhere. Take $x\in K$ within $\delta>0$ of the infimum for $b_W$. For **every** edge set $A$, the prices $b_W-\mathbf 1_A$ are still minimized by $W$. Each edge of $W$ costs at most one, and every other edge costs at least one. Subtracting the two price guarantees gives

$$
x(A)\le |A\cap W|+2\eta+\delta.
$$

Choose $A$ to consist of all positive excesses. Thus $\sum_e(x_e-\mathbf 1_W(e))_+\le2\eta+\delta$, regardless of cancellations in the original objective. Here $s_+=\max(s,0)$. The estimate does not rely on nonnegative coordinates.

The factor two in this step is sharp. On four vertices choose $e\in W$, $f\notin W$. Start with every matching vector shifted by $\eta/2$ on $f$. Add the point $\mathbf 1_W+2\eta\mathbf 1_e-(\eta/2)\mathbf 1_f$ and take the convex hull. The shifts cost at most $\eta$ and the extra point can undercut the true minimum by at most $\eta$. That point minimizes $b_W$ and has positive excess $2\eta$.

### 2. Repeat the hard graph

Use $t$ disjoint copies of the [degree-three graph][graph] $\Gamma_m$ and pair the remaining vertices arbitrarily. Let $F$ contain all edges except copied graph edges and those fixed padding pairs. For each edge $e$ of $\Gamma_m$, let $z_e$ be the sum of $x$ on its $t$ copies.

Define an output set of vectors $y$ on $m$ vertices by allowing any $x\in K$ and

$$
y=(z-u+v)/t,\qquad u,v\ge0,\qquad
\sum_e u_e+2x(F)\le4\eta+2\delta.
$$

Extend $y$ by zero on nonedges and diagonal pairs, as required by the [coordinate convention][pairs]. The new formulation costs only $2|E(\Gamma_m)|+1\le3m+1$ extra matrix rows. Put $u,v$ and the unused allowance on the diagonal of a separate block, with all off-block entries zero. All other conditions are affine equations.

For a perfect matching $M$ of $\Gamma_m$, use the $W$ consisting of its $t$ copies and the padding pairs. Choose $x$ by Step 1, $u=(z-t\mathbf 1_M)_+$ and $v=(t\mathbf 1_M-z)_+$. The copied edges and $F$ are disjoint. Hence $\sum u_e+\sum_{f\in F}(x_f)_+\le2\eta+\delta$. This gives the required allowance and $y=\mathbf 1_M$ exactly.

### 3. Test all the odd cuts

For an odd subset $U$ of the $m$ vertices charge one on the copied graph edges crossing its cut, two on $F$ and zero elsewhere. This price vector dominates the sum of the $t$ individual odd-cut indicators on $K_N$. An edge between two copies can be charged twice. Every genuine perfect matching has cost at least $t$.

Apply that comparison **only to matchings**. The price guarantee itself gives $z(\delta U)+2x(F)\ge t-\eta$ for all $x\in K$, including signed vectors. Therefore every output satisfies

$$
t y(\delta U)\ge t-\eta-2x(F)-\sum_e u_e\ge t-5\eta-2\delta .
$$

For every sufficiently small $\delta>0$, apply [Theorem 5.3(b)][sandwich] with weakening $(5\eta+2\delta)/t$. The loss of one matrix row there combines with the extra $3m+1$ rows above. Now let $\delta$ tend to zero in the numerical lower bound. No limit of feasible matrices is taken.

### Testing just two prices at a time

If only the two menus are tested, replace $b_W-\mathbf1_A$ by the sum of the indicators of $E\setminus(A\cap W)$ and $E\setminus(W\cup A)$, where $E$ is the complete edge set. Both are minimized by $W$. Step 1 now costs $3\eta+\delta$. In Step 3 charge only one on $F$. The price still dominates half the sum of the odd-cut indicators, so its minimum is at least $t/2$. Use allowance $\sum u_e+x(F)\le3\eta+\delta$. Then $ty(\delta U)\ge t/2-4\eta-\delta$, which gives an exponential bound for fixed $\eta$ by taking $t>8\eta$.

## What the tests cannot justify

With only the menu $\{0,1\}$, exact prices alone need not even put a single matching in the closure. For every even $N\ge4$, take the convex hull of the barycenter of all perfect matchings and all vectors $\mathbf 1_W+10\mathbf 1_e$ with $e\in W$. If any edge is free, some optimal matching uses a free edge. Adding ten there changes no cost. For the all-ones objective the barycenter is exact. All other listed vectors have total weight strictly above $N/2$, so the only point of total weight $N/2$ is the barycenter. This example blocks a direct containment argument. It gives no small formulation for that single menu.

[Finding 7](../../formula-matching/Witness.md) still matters on odd orders, where the matching family is empty. The priced problem above explicitly requires even order. [Finding 39](../../formula-matching/README.md) concerns arbitrary perturbations of individual slack entries. Here the containment and the weakened inequalities hold simultaneously in one set. The [Lean deduction][transfer] uses precisely this property.

[Exact checks](prices.py) cover all 729 ternary prices in the signed example, all binary prices on four and six vertices, and three tests of the copied cuts against every perfect matching, including padding. Run `python3 -B prices.py | diff -u prices.log -` to reproduce the [log](prices.log). [Prices.lean](Prices.lean) checks four finite inequalities over the reals. They cover optimality of $W$ after lowering prices, the positive excess bound, the correction budget under disjoint aggregation and the final odd-cut arithmetic. [The Lean log](lean.log) records the axioms for each. With Lean 4.34.1 and the [pinned Mathlib](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lakefile.toml#L10-L13) on the search path, replay with `lean -DautoImplicit=false Prices.lean`. The graph construction, SDP representation, two-menu variant and application of Theorem 5.3 are written arguments. The three-price reduction was independently reviewed. We did not rebuild the upstream project.

[overview]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/README.md#L5-L7
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/intro.tex#L12-L17
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Statements.lean#L18-L27
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Definitions.lean#L26-L41
[odd]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Statements.lean#L29-L38
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Matching.lean#L51-L56
[pairs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Definitions.lean#L53-L71
[sandwich]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L31-L39
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Matching.lean#L43-L56
[free]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Formulations/FreeVariables.lean#L34-L54
