# Note 219 · Can one facet survive every window?

**Yes. A facet of a three-dimensional polyhedron can survive all 32 histories, including 31 in which it has already reached level zero.** The example starts at the exact length cutoff in [Proposition 2.5][goal] and needs no exceptional elements. It rules out interpreting the [introductory intuition][intro] as a guarantee that any given facet disappears. The introduction qualifies that intuition. The theorem asks how many facets remain in total.

We checked the effect on that total independently of the paper's [geometric decay argument][end]. For **every** choice of legal splitting witnesses, even choices made in response to the entire history so far, at least $735/1024$ of all left/right histories meet the required support bound. Every history has the required length. Histories count with multiplicity if they give the same minor. This verifies the last step of Proposition 2.5, on which [Theorem 2.6][rec] and the diameter bound depend. It assumes the preceding splitting and smallness lemmas.

## A facet that never disappears

Take $r=1$, $d=3$, $N=5$, $\rho=1/256$ and $t=M(1,3)=(2^{55})^5 3^5$. Form the product of a convex polygon with $2(t-1)$ sides and the ray $[0,\infty)$. This pointed polyhedron has $n=2t-1$ facets. The bounded edges form a cycle on the base. Distances from any one vertex run from 0 to $t-1$. The base inequality is tight at every vertex, and its normal is nonzero. Its singleton therefore belongs to every one of the [actual distance layers][geom].

A proper interval of $w$ layers touching either end gives one arc of $2w-1$ vertices. It meets $2w$ side facets. An interior interval gives two arcs of $w$ vertices each and meets $2w+2$ side facets. Including the base gives $2w+1$ or $2w+3$ facets, always at most $4w+1$.

At each node of length $T$ keep both the first and the last $w=\lfloor T/(2P+2)\rfloor$ layers as options. These are [minors][minor] with the empty face as link. The [parameter bounds][param] give $w\ge1$ throughout, as checked below, and

$$
4w+1\le5w\le5t/(2P+2)\le\rho n.
$$

Indeed $n\ge t$ and $P=256rN\ell q/\rho^3$ with $\ell,q\ge1$. For **any** subset of labels and weight $h>0$, let $s$ count its supported labels in a window. The [partition sum][partition] is at most $(1+h)^s$ by summing over all subsets of those labels. Its logarithm is at most $hs\le\rho hn$. So either window is small on every subset at every required scale.

Now use an empty exception set and assign every positive-level label to the left part of the [split][split]. On the left all such labels drop a level. On the right none do. A bottom label stays at zero. These are legal choices at every node, including nodes where all labels have already dropped. Only the all-right history keeps the base at level one. Every history still contains it. In particular, the number of successful drops cannot by itself certify removal.

[Exact arithmetic](polygon.py) bounds $\ln 2$ by taking 128 terms of $2\operatorname{atanh}(1/3)$ and bounding the remainder by a geometric series. Both rational endpoints give the same floor at every step. The final length is 46,115,305. Two histories use 92,230,611 facets each and the other 30 use 92,230,613 each. All meet the target. The script also checks the interval count by direct enumeration on 18,420 intervals of smaller cycles. It uses the formula for the large polygon.

## What works for every splitting tree

Take general integers $r,d,n\ge1$. Write $N=5r$, $D=1/\rho=64r4^r$, $C=4P+4$. The [length estimate][cost] gives $C^N\le M(r,d)$. Starting from $t\ge M(r,d)$, at round $i$ the current length $T$ is at least $C^{N-i+1}$. Hence $T/(2P+2)\ge1$ and its floor is at least half its value. Both options in [Lemma 8.2][windows] have length at least $T/C$. By induction and composition of minors every leaf has length at least $t/M(r,d)$.

[Initialize][initial] every label at level $r$. At round $i$ the smallness parameter is $i/D$, in the [admissible range][param]. At each level $j+1$, for $0\le j<r$, the [exception set][exception] has size at most $4in/D$. Its members stay put on both branches. Every other label at that level drops by one on exactly one branch and stays on the other. Bottom labels stay put. The [two legal updates][updates] each preserve smallness with parameter $(i+1)/D$ before the source chooses the better potential. At the end the [singleton estimate][bottom] bounds the number of **supported** bottom labels by $2(N+1)n/D$. This argument requires the prescribed updates. Arbitrary pairs of minors do not suffice.

For $m$ steps left, give a label at level $j$ the score

$$
B(m,j)=\sum_{a=0}^{j-1}\binom ma.
$$

The score is zero at level zero. At a leaf it is one for each positive level. Suppose there are $m=N-i$ steps **after** the current round. For a nonexceptional label at level $j+1$, Pascal's identity gives
$B(m,j)+B(m,j+1)=B(m+1,j+1)$.
An exception instead contributes an extra $B(m,j+1)-B(m,j)=\binom mj$. Summing over levels costs at most $(4in/D)B(m,r)$ per node. This telescoping sum avoids paying the largest possible cost separately at every level.

There are $2^{i-1}$ nodes in round $i$. Write $p_m=B(m,r)/2^m$ and let $U$ be the sum of the leaf support sizes. Summing the excess charges and adding the supported bottom labels gives

$$
\frac{U}{2^N n}\le p_N+\frac2D\sum_{i=1}^N i\,p_{N-i}+\frac{2(N+1)}D.
$$

No assumption about independence between labels or rounds entered this count. To compare with the target $n/2^r$, multiply the right side by $2^r$. For $r=1,2,3$ the results are $289/1024$, $13831/65536$ and $906839/6291456$. For $r\ge4$ the binomial expansion gives $B(m,r)\le4^{r-1}(5/4)^m$. Thus $2^rp_N\le (3125/4096)^r/4\le1/8$. Using $p_m\le1$ for the rest gives at most $2^r(5r+1)(5r+2)/D\le1/8$, since $(5r+1)(5r+2)\le32r^2$ and $4r\le2^r$ in this range.

The average support is therefore at most $(289/1024)n/2^r$. Each failing history contributes more than $n/2^r$, so at most a $289/1024$ fraction fail. If $n<2^r$, every successful leaf has empty support. This supplies the existence required by the [formal statement][statement] even when a particular label can survive every history on other inputs.

## Cross-check and limits

For the [alternative schedule](../../proof-scope/Rounds.md), use $m$ levels, $z=11/2$, $N\le7m$ with $(22/13)^N\ge z^{2m}$ and $\rho=1/(256m^3z^m)$. The same weighted binomial estimate gives $p_N\le z^{m-1}((1+1/z)/2)^N\le z^{-m-1}$. Relative to $n/z^m$, the remaining terms cost at most $z^m(N+1)(N+2)\rho\le72/(256m)$. The total is at most $2/11+72/256<1/2$. This separately checks that schedule's support step. [Rounding and subsequent recursion](Products.md) are separate questions.

[Windows.lean](Windows.lean) proves the tree calculation, the uniform bound and the history count for the paper's parameters. Its hypotheses encode the transitions, exception caps and leaf inequality. The correspondence to the upstream lemmas, the polyhedral example and the alternative schedule are written arguments. The standalone file does not reprove the splitting lemma or rebuild Note 219. The Python calculation also propagates the counts forward with the full allowance at each level and checks agreement with the binomial formula for $1\le r\le64$.

Run from this directory and compare with the [Lean transcript](Windows.log) and [arithmetic transcript](polygon.log).

    lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Windows.lean
    python3 -I -B polygon.py

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/intro.tex#L13-L26
[goal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/layers.tex#L68-L90
[geom]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/diameter.tex#L39-L47
[param]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L3-L22
[end]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L107-L133
[partition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/partition.tex#L11-L28
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Statements.lean#L36-L45
[minor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/LayerSystems.lean#L53-L60
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/LongMinor.lean#L48-L89
[initial]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds/Levels.lean#L60-L90
[bottom]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds/Levels.lean#L92-L123
[exception]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds/Steps.lean#L30-L32
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Dichotomy.lean#L24-L25
[windows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds.lean#L102-L109
[updates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds.lean#L140-L167
[rec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Recursion.lean#L16-L42
