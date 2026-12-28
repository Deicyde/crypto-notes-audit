# Note 219 · How much of the ground set can two windows share?

**The quadratic loss in [Lemma 7.3][either] is necessary, even on first-round windows of a layer system at the exact length cutoff.** The [paper][limits] describes this loss as one source of its overhead. Here is a family on which no split works, even after the [allowed exceptions][almost]. The largest $D$ on which the common log partition function reaches $b|D|/2$ has size

$$
(8+o(1))\rho^2 n.
$$

The lemma guarantees $\rho^2 n/4$. Thus even replacing the quadratic dependence by any fixed smaller power of $\rho$ would fail. It gives no lower bound on the number of steps or on the diameter of any polyhedron.

## A layer system that forces sharing

Extend the [paper's matrix example][grid] by enlarging each cell, limiting the rank, and giving every term a private label. For integer $r\ge5$ put

$$
d=2^{6r^2-1},\quad p=d-1,\quad a=64r4^r=1/\rho,\quad
m=a/2-3,\quad t=M(r,d),\quad n=(m^2+1)t .
$$

Thus $r$ is exactly the choice of [Corollary 9.1(b)][cor]. Use [the prescribed parameters][par], with $\ell=\ln(4a)$, $q^r=2da\ell$, $Q=q^{r-1}$ and $h=Q/n$. At the first call to the dichotomy all elements are at level $r$, the allowance is $\rho$, and

$$
b=\frac{\rho^2 h}{32\ell}=\frac{d}{16anq}.
$$

Use an $m\times m$ grid with $t$ distinct elements per cell and $t$ private labels outside the grid. Take [the first and last windows][windows] of length $w=\lfloor t/(2P+2)\rfloor$. The [cost and starting estimates][start] give $w\ge1$, a nonempty middle, and the required initial smallness. In each term take all sets of at most $p$ grid elements from a single block, with or without that term's private label. Blocks are rows in the first window, columns in the last, and individual cells everywhere between them.

This is a [layer system][system] of rank $d$. Every maximal face contains the term's private label. Untagged faces common to both windows are confined to one cell and occur throughout. Every other face occurs in an interval. Let $L,R$ denote the unions on the first and last windows.

## Why even the relaxed split fails

A split requires both $\Phi_L(h;A)$ and $\Phi_R(h;B)$ to be at most $\rho hn$. Delete any $Y$ of size at most $4\rho n$. In any assignment of the rest to $A,B$, the sum of the row counts of $A$ and the column counts of $B$ is at least $m^2t-4\rho n$. One of these $2m$ lines has at least $px$ assigned grid elements, where

$$
x=\left\lfloor\frac{m^2t-4\rho n}{2mp}\right\rfloor,\qquad
\rho(1+\rho)n\le px\le 2\rho n.
$$

Indeed the lower bound on the average divided by $n$ equals $\rho(1-4\rho-1/(m^2+1))/(1-6\rho)$. Here $1/(m^2+1)\le\rho/4$ and rounding costs at most $p/n\le d^{-4}\le\rho^2/4$.

Divide those $px$ elements into $p$ groups of size $x$. Choosing at most one per group respects the rank cap. On the corresponding side the [log partition function][phi] is at least

$$
p\ln(1+hx)\ \ge\ phx(1-hx/2)\ >\ \rho hn .
$$

For the strict inequality, $hx\le2\rho Q/p\le8\ell/q\le64r/2^{6r}<\rho$, since $r^2\le2^r$ for $r\ge5$. So neither the [paper's split][either] nor Lean's almost split can succeed on this pair.

## Why all choices are limited

The [overlap argument][overlap] selects **one** intersection that is large relative to both dense sets. For the row and column sets here, every intersection has size $t$, barely above the averaging guarantee $(mt)^2/n$. Each full line is [dense][dense] on its own side. Put $z=\lfloor mt/p\rfloor$. The same grouping bound at scale $b$ gives at least $bpz(1-bz/2)$, which is at least $(1-\rho/8)bmt$ since $p/(mt)\le d^{-4}$ and $bz\le4\rho Q\,\rho^2/(32p\ell)<\rho/8$. Also $mt>\rho n/2$. This calculation does not assume the [formal selection][formal] chooses these particular sets.

Could the proof do much better by merging many overlaps? For **any** weights $0\le\sigma_i\le b$, each common face lies in a single cell, so even after dropping the rank cap

$$
Z_{L\cap R}(\sigma)\le m^2(1+b)^t,\qquad
\Phi_{L\cap R}(\sigma)\ge\tfrac12\sum_i\sigma_i
\ \Longrightarrow\ \sum_i\sigma_i\le 2bt+4\ln m < (2+\rho)bt .
$$

For the last inequality, the [parameter bounds][start] give $2^{6r}\le q\le 2^{6r+12}$ and $\ell\le8r$. Using $a\le2^{3r+6}$ gives $bt\ge2^{6r^2-15r-35}>2^{4r+11}\ge4a\ln m$.

Conversely take a whole cell and add arbitrary elements to reach $\lfloor2(1-2\rho)t\rfloor$. The same grouping argument inside that cell, with $y=\lfloor t/p\rfloor$, gives $\Phi_{L\cap R}(b;D)\ge bpy(1-by/2)\ge(1-2\rho)bt$, since $p/t\le\rho$ and $by<\rho$. This $D$ qualifies since $t>\rho^2 n/4$. The upper bound applied to $\sigma=b\mathbf1_D$ and $t/(\rho^2 n)\to4$ now give the asserted limit.

**Effect on the proof.** The [step][step] spends $b|D|$ and needs half of that amount back as a drop in the log partition function. The argument provides the stated amount. On this example the middle alone already has log partition function at scale $h$ at most $2ht+2\ln m<\rho hn$ by summing over cells and allowing one private label. Hence after the outside windows are removed, the unions of all links inside the remaining window are small there. The [minor and recursion][recur] feeding the [diameter bound][cor] survive. No geometric realization of these abstract layers is assumed.

[Exact checks](shared.py) enumerate all 49,152 restricted partition sums for two small tagged grids and certify the displayed inequalities by rational bounds at ten actual parameter choices. At $r=5$, [the log](shared.log) puts the normalized maximum between $8.000244146$ and $8.000292977$. The proof for all $r\ge 5$ is a written argument.

[either]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/dichotomy.tex#L55-L77
[limits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/limits.tex#L1-L3
[almost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds/Steps.lean#L30-L36
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/counting.tex#L3-L9
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/diameter.tex#L5-L35
[par]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L3-L11
[windows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds.lean#L119-L138
[start]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L104-L121
[system]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/LayerSystems.lean#L36-L60
[phi]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/partition.tex#L3-L7
[overlap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/dichotomy.tex#L65-L76
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Dichotomy.lean#L27-L57
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds/Steps.lean#L75-L101
[recur]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/layers.tex#L70-L90
[dense]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/dichotomy.tex#L3-L15
