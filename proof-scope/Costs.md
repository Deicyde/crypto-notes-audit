# Note 219 · Where the published bounds cross

**The paper's approximate comparisons are sound.** Floors make the first crossings temporary. For $d=2^L$, $n=2d$, Corollary 9.1(a) first beats Todd's displayed bound at $L=1216$, loses the advantage at $1217$, and holds it permanently from $1225$. Adapting the parameters in Theorem 2.6 improves the comparison further.

This note uses only [the original recursion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Recursion.lean#L16-L30) and [its published cost](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/LayerSystems.lean#L59-L60). The [modified choice of window](Rounds.md) is a separate result.

## Exact comparisons on powers of two

The paper [estimates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/diameter.tex#L23-L25) crossings just above 1200 and near 3800. The [Lean overview](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/README.md#L45-L47) lists these as informal remarks. We compare positive integer exponents $L$ with all logarithms below in base two.

| Comparison | First formula in Corollary 9.1, best fixed $r$ | Theorem 2.6, allowing new $r$ and rank at each step |
|---|---|---|
| Todd, $d^{\log d}$ | $1216$, $1219$–$1220$, every $L\ge1225$ | Every $L\ge791$ |
| Explicit window product $H_L$ below | $3785$–$3798$, every $L\ge3800$ | Every $L\ge2253$ |
| Leading term alone, $2^{L^2/2}$ | $3788$–$3790$, $3793$–$3798$, every $L\ge3803$ | Every $L\ge2261$ |

Each cell gives **all** positive integer $L$ where the associated new upper bound is strictly smaller. The paper writes the old product with unspecified constants. Our middle row fixes one concrete convention and the last row shows sensitivity to that choice. These are comparisons between upper bounds. They give no corresponding lower bound on the diameter.

### Choosing an explicit old product

By the [halving lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Examples/Halving.lean#L16-L41), a system of length $t$ with current rank bound $b$ and symbol count $s$ has a minor of length $w=\lfloor t/(2b+2)\rfloor$ supported on at most $\lfloor s/2\rfloor$ symbols when $w\ge1$. Thus $w\le F(b,\lfloor s/2\rfloor)$, also true when $w=0$. The rounding is handled by bounding $t+1$ by $(2b+2)(w+1)$. At every step we can replace $b$ by $\min(d,s)$ because no face exceeds the symbol count. At zero symbols $F(d,0)+1=2$. For $n=2d$ this gives

$$
F(d,2d)+1\le H_L=2(2d+2)^2\prod_{j=0}^{L-1}(2\cdot 2^j+2).
$$

Writing $B=(L^2+5L+6)/2$, the ratio $H_L/2^B$ is $(1+2^{-L})^2\prod_{j=0}^{L-1}(1+2^{-j})$. The factor at $j=0$ is two. The other increments sum to one and their product of factors is at most $e$. Hence $B+1\le\log H_L<B+3$.

### Certifying strict inequalities

The logarithm of one cost at rank $2^b$ is

$$
g(r,b)=30r^2+245r+30r\log r+5b.
$$

The fixed choice minimizes $(\lfloor(L+1)/r\rfloor+1)g(r,L)$. For $L\le4000$ every $r\ge128$ is excluded by the lower bound $(L+1)(30\cdot128+245)$, which already exceeds every comparator.

For the adaptive product put $C_{-1}=0$ and

$$
C_t=\min_{1\le r\le t+1}\bigl(g(r,t)+C_{t-r}\bigr).
$$

This is the least logarithm of a product from $2^t$ symbols and rank cap $2^t$, iterating until zero symbols. Larger $r$ would cost more and reach the same empty set. At the initial $2^{L+1}$ symbols only the first rank cap changes, so the answer is $C_{L+1}-5$. For $0\le t\le4001$ an $r\ge37$ can be split into two nearly equal parts. The saving on $30r^2$ alone is at least $60\cdot18\cdot19>5\cdot4001$, paying for the additional rank term. The $r\log r$ term only gets smaller. Both steps are legal since $r\le t+1$.

[The script](costs.py) encloses each $\log r$ with denominator 4096 using the bit length of $r^{4096}$, then propagates lower and upper bounds separately through each minimum. The enclosures give strict comparisons in every case. For $L\ge4000$, $r=25$ suffices permanently. As $\log 25<5$, its logarithmic cost is below

$$
(L+26)(28625+5L)/25 < L^2/2.
$$

The second inequality holds at 4000 and its cleared quadratic margin is increasing thereafter. Adapting the rank cannot make this product worse.

At $L=4000$ the [paper's Lean witness](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Examples/Geometry.lean#L163-L179) has exponent at most $7{,}788{,}375$ on base two, below $1950L$. The [separate lower estimate for functions satisfying the old recurrence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Examples/Geometry.lean#L181-L227) gives $\binom{3986}{2}=7{,}942{,}105\ge1985L$. Neither estimates the actual diameter from below. The [adaptive schedule](costs.log) has a product with floor of the base-two logarithm $5{,}596{,}110$, so $\Delta(d,2d)<d^{1400}$. Run `python3 -B costs.py` to reproduce the table and that integer certificate.

## How far adapting the published recursion can go

Put $D=\log d$, $T=\log n$, $n\ge d\ge2$. Consider all products obtained by applying Theorem 2.6 until no symbols remain, choosing an arbitrary positive integer $r$ at each step and resetting the rank cap to the smaller of $d$ and the current symbol count. Let $J$ be the minimum base-two logarithm of such a product. Then

$$
J=10\sqrt6\,\sqrt D\,(T-D/3)+15 T\log D+O(T)
$$

uniformly for $n\ge d$. In particular the best leading coefficient from these products at $n=2d$ is $20\sqrt6/3$. This calculation concerns one proof method. It places no restriction on smaller bounds from different arguments or earlier termination with a separate estimate.

### Upper estimate

At a current count $s\ge2$ put $y=\log s$, $A=\min(D,y)$ and $r=\lceil\sqrt{A/6}\rceil$. Then $1\le r\le y$. Indeed $r=1$ for $1\le y<2$, and $1+\sqrt{y/6}\le y$ for $y\ge2$. The intervals $[y-r,y]$ for successive steps have disjoint interiors in $[0,T]$ since the next count is $\lfloor s/2^r\rfloor$. The logarithmic cost per unit of interval length is

$$
g(r,A)/r=30r+245+30\log r+5A/r
\le 10\sqrt6\sqrt A+335+15\log D.
$$

Here $5A/r\le30r$, $r\le\sqrt{A/6}+1$ and $r\le2\sqrt D$. Over that interval, $\sqrt A-\sqrt{\min(D,u)}\le r/\sqrt A\le1+1/\sqrt6$. Integrating, and allowing a final cost of 275 for $s=1$, gives

$$
J\le 10\sqrt6\int_0^T\sqrt{\min(D,u)}\,du+(370+15\log D)T+275.
$$

The integral equals $\sqrt D(T-D/3)$.

### Matching lower estimate for these products

For $A\ge0$ define $f(A)=10\sqrt6\sqrt A+15\log\max(1,A)$. Each step satisfies $g(r,A)/r\ge f(A)$. When $A\le6$, even 245 exceeds $f(A)$. Otherwise put $v=\sqrt{A/6}\ge1$ and $x=r/v$. Subtracting $f(A)$ from the cost per unit gives

$$
245-15\log6+30\{v(x+x^{-1}-2)+\log x\}.
$$

The braces are nonnegative for $x\ge1$. For $0<x<1$ use $\log(1/x)\le1/x$ to bound them below by $x-2\ge-2$. Thus the difference is positive.

After $p$ bits of reduction the count is $\lfloor n/2^p\rfloor$. Until $p$ exceeds $\lfloor T\rfloor$ the rank logarithm is at least $\min(D,\lfloor T\rfloor-p)$. The decreasing function $f(\min(D,\lfloor T\rfloor-p))$ is therefore bounded above by the cost per unit at each step's left endpoint and throughout the step. Summing yields

$$
J\ge \int_0^{\lfloor T\rfloor} f(\min(D,u))\,du.
$$

Extending that integral to $T$ costs at most $f(D)=O(T)$. The logarithmic part integrates over $[0,T]$ to $15(T\log D-(D-1)/\ln 2)$. This proves the matching estimate, including the second term.
