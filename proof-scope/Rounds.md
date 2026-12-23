# A smaller leading constant for Note 219

**The splitting lemma in Note 219 gives a stronger uniform bound with a different way to choose between the two windows.** For $D=\log_2 d$, $T=\log_2 n$ and $n\ge d\ge2$, the argument below gives

$$
\log_2 F(d,n)\le (c+o(1))\sqrt D\,T,\qquad
c=\frac{4\sqrt{3\log_2(11/2)}}{\log_2(22/13)}\in(14.315,14.316).
$$

The error tends to zero as $d\to\infty$ uniformly in $n\ge d$. The [geometric reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra.lean#L62-L79) gives $\Delta(d,n)<F(d,n)$, so the same exponent bounds the diameter. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/intro.tex#L13-L19) gives $10\sqrt6\approx24.495$. The distinction is in the constant. The order $\sqrt{\log d}$ is unchanged.

This is a written deduction from the pinned lemmas. We make no claim about priority. [Standalone Lean checks](Potential.lean) cover the modified averaging step. The full deduction has not been formalized.

## What changes in a round

The paper measures every element at a positive level in each round. If an element misses a chance to move down because it belongs to an exceptional set $Y_j$, it can contribute a large error to the [potential estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L79-L100). Instead, **mark it permanently the first time this happens**. Count the marked elements directly. Apply a geometric potential only to the rest.

Marks affect only the choice between windows. The partitions, complexes, weights and smallness tests still refer to all elements. In particular, no step deletes marked elements or assumes that they have left the support.

Fix $m\ge1$ levels above zero. Write

$$
z=11/2,\quad a=\log_2 z,\quad \delta=\log_2(22/13),\quad
N=\left\lceil\frac{2am}{\delta}\right\rceil,\quad
\rho=\frac{1}{256m^3z^m}.
$$

Since $(22/13)^7>z^2$, we have $N\le7m$. As in the source put

$$
\ell=\ln(4/\rho),\quad q=(2d\ell/\rho)^{1/m},\quad
P=256mN\ell q/\rho^3,\quad C=4P+4.
$$

The powers and the ceiling defining $N$ need no floating-point comparisons. Equivalently $N$ is the least positive integer with $(22/13)^N\ge z^{2m}$.

Take a convex sequence of rank at most $d$ on $n\ge1$ elements and length at least $C^N$. Place everything at level $m$, with nothing marked. As $q^m=2d\ell/\rho$, the [initial smallness lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds/Levels.lean#L59-L74) supplies the first allowance $\rho$.

For round $i=1,\ldots,N$ use allowance $\varepsilon=i\rho$. The exact [admissibility condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds.lean#L18-L24) holds since

$$
m\,256\varepsilon\ell q/\rho^4\le P,\qquad 0<\rho\le1,\qquad q\ge1.
$$

The current length $t$ is at least $C^{N-i+1}$. With $w=\lfloor t/(2P+2)\rfloor$, we have $w\ge1$, $(2P+2)w\le t$ and $w\ge t/C$. The [splitting lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds.lean#L102-L106) supplies two minor windows of length $w$ that work for every positive level at once. At each such level the [exceptional set](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds/Steps.lean#L30-L32) has size at most $4i\rho n$. The [remaining elements split](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Dichotomy.lean#L23-L25) into those to move down if we choose the left window and those to move down if we choose the right window.

Both choices preserve [smallness with the next allowance](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds/Levels.lean#L76-L90), by the same argument used [before the potential comparison](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds.lean#L141-L158). Each keeps length at least $t/C$. Thus the choice below does not compromise the induction.

## The accounting

Mark the union of that round's exceptional sets before choosing a window. Define the potential as the sum, over unmarked elements at levels $j\ge1$, of $z^{j-1}$. An element just marked contributes zero to both proposed new potentials. Every remaining unmarked positive-level element moves down in one choice and stays in the other. At level one a descent eliminates its contribution. At higher levels a descent multiplies it by $1/z=2/11$. Therefore the two proposed contributions add up to at most $13/11$ of the old one. Choosing the smaller total gives a factor of at most $13/22$ in every round.

The initial potential is $z^{m-1}n$. After $N$ rounds the support of the resulting minor is bounded by the sum of three counts.

| Elements counted | Upper bound | In units of $n/z^m$ |
|---|---:|---:|
| Ever marked | $\sum_{i=1}^N4mi\rho n=2mN(N+1)\rho n$ | $112/256$ |
| Unmarked at positive levels | $(13/22)^N z^{m-1}n$ | $1/z=2/11$ |
| Supported at level zero | $2(N+1)\rho n$ | $16/256$ |

The first and last estimates use $N\le7m$ and $N+1\le8m$. The second uses the definition of $N$ and the fact that each positive contribution is at least one. The last uses the [bottom-level support lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds/Levels.lean#L92-L108) with final allowance $(N+1)\rho$. Double counting a marked element at level zero is harmless. The three coefficients sum to $15/22<1$.

The final minor therefore has at most $\lfloor n/z^m\rfloor$ supported elements and retains at least $C^{-N}$ of the initial length. Applying this to a longest layer system, using [renaming](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/LargestLength.lean#L71-L97) and [the source's recursion argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Recursion.lean#L16-L30), gives

$$
F(d,n)\le C^N F(d,\lfloor n/z^m\rfloor).
$$

If the longest system has length below $C^N$, the same inequality follows from $F\ge1$. Thus this recursion holds for every $d,n,m\ge1$.

## Asymptotics

Iterating at fixed $d,m$ reaches zero symbols in at most $\lfloor T/(am)\rfloor+1$ steps, as successive downward roundings can only decrease the count. Since [the last factor is one](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/LargestLength.lean#L28-L41),

$$
\log_2 F(d,n)\le (T/(am)+1)N\log_2 C.
$$

We have $\log_2(1/\rho)=am+3\log_2 m+8$ and $\ell=O(m)$. Thus $\log_2 q=D/m+O(1)$ and $\log_2 C\le D/m+3am+O(\log_2(2m))$. Take $m=\lceil\sqrt{D/(3a)}\rceil$. Then $N/(am)=2/\delta+O(1/m)$, $am/T=O(1/\sqrt D)$ and $D/m+3am=2\sqrt{3aD}+O(1)$. Substitution proves the stated uniform bound.

## An integer certificate at the paper's example

For $d=2^{4000}$ and $n=2d$, [the source](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Examples/Geometry.lean#L162-L179) proves $\Delta<d^{1950}$. The modified argument gives

$$
\Delta(d,2d)< F(d,2d)\le 2^{3422225}<d^{856}.
$$

Here we can change $m$ between applications and reset the rank bound to the current number of symbols whenever that is smaller. The [verifier](rounds.py) uses a current power-of-two cap $2^t$ on the symbols and $d'=2^{\min(t,4000)}$ on rank. A step takes $h=\lfloor\log_2(z^m)\rfloor$ bits off $t$. This is safe since $z^m\ge2^h$. Once $t<0$ no symbol remains.

For the length cost, set $u=1/\rho$ and $E=1+\lfloor\log_2(4u)\rfloor>\ell$. Since $P\ge1$,

$$
C^m\le(8P)^m < (2048mNEu^3)^m(2Eu)d'.
$$

The script rounds the base-two logarithm of the rational coefficient up and uses integer ceilings after division by $m$. A short dynamic program chooses one schedule with $1\le m\le64$. The [log](rounds.log) gives every choice in order. No optimality of that finite schedule is needed.

Run `python3 -B rounds.py` and `lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Potential.lean`. The script also encloses both logarithms defining the leading constant by rational intervals obtained from integer powers. In Lean, multiplying the potential by $2^{m-1}$ gives integer weights $11^{j-1}2^{m-j}$. The [checked lemmas](Potential.log) prove the one-element inequalities, their sum for arbitrary finite lists, the better-window choice and its iteration. The splitting lemma and the geometric reduction are upstream results.
