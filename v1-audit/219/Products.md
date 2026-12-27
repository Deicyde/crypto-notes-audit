# Note 219 · Does the recursion still work once fewer than d elements remain?

**Yes.** The [diameter theorem][goal] requires $n\ge d$. The recursion soon takes the support budget below $d$, often at the very first step. Both [Theorem 2.6][rec] and its [proof][proof] permit this. We checked the uniform constant $10\sqrt6$ directly from the recursion. The finite bounds below also let us test the [earlier asymptotic calculation][prior] at integer rounding boundaries.

## An integer calculation of the total loss

Write $A,X$ for the binary lengths of $d,n$, where $1\le d\le n$. All logarithms below have base two. At current budget $b>0$ put $m=\min(d,b)$. Every face has at most $b$ elements, so the [actual definition][defs] gives $F(d,b)=F(m,b)$. Choose any integer $r\ge1$, pay the factor $M(r,m)$ and replace $b$ by $\lfloor b/2^r\rfloor$. The new rank cap is again the minimum of $d$ and the new budget. Stop at zero, where [$F(d,0)=1$][zero]. Thus even a recursion restricted to rank at most the current budget would suffice.

Let $P$ be the smallest product obtainable this way. Set $C=10\sqrt6$, $R=\lceil\sqrt{A/6}\rceil$ and

$$
I=\int_0^X \sqrt{\min(A,t)}\,dt=\sqrt A(X-A/3).
$$

Then

$$
\log F(d,n)\le\log P,\qquad
CI+(160+15\log A)X\le\log P\le CI+(325+15\log A)X .
$$

To see this, let $x$ be the binary length of $b$ and $a=\min(A,x)$. Taking $r>x$ costs more than taking $r=x$ for the same result. Otherwise the new binary length is exactly $x-r$. Since $a-1\le\log m<a$, the [cost formula][cost] gives

$$
\log M(r,m)=Cr\sqrt a+30(r-\sqrt{a/6})^2+245r+30r\log r+5(\log m-a).
$$

The first terms sum to at least $CI$ by right endpoint rectangles. To bound the rest, write $v=\sqrt{a/6}$. For $r<v$, the tangent bound on the logarithm gives $\log(r/v)\ge-3(v-r)/(2r)$. For $r\ge v$ it is nonnegative. Completing the square therefore gives

$$
30(r-v)^2+30r\log(r/v)\ge-30\cdot9/16\ge-17.
$$

Since $30\log v=15\log a-15\log6$ and $15\log6<40$, the remainder is at least $(183+15\log a)r$. The right endpoint sum for the logarithm dominates the integral of $\log\max(1,\min(A,t))$ on $[0,X]$, which equals $X\log A-(A-1)/\ln 2$. Using $A\le X$ and $1/\ln 2<1.5$ proves the lower bound.

For the reverse bound take $r=\lceil\sqrt{a/6}\rceil\le x$. The terms beyond the right endpoint rectangle now contribute at most $(275+30\log R)r$. The rectangles overestimate the integral by at most $R\sqrt A$ because each width is at most $R$ and the increases of the integrand telescope. Since $R\sqrt A\le 2X$ and $2C<50$, these errors cost at most $(325+30\log R)X$. Finally $R\le\sqrt A$ by inspection for $A=1,2$ and by $1+\sqrt{A/6}\le\sqrt A$ for $A\ge3$.

## Impact on Theorem 1.1

[The diameter is below $F$][diam]. As $d$ grows, the additive error divided by $X\sqrt A$ vanishes independently of $n\ge d$. Replacing binary lengths by logarithms also gives a uniformly vanishing relative error. For $n=2d$ the leading coefficient in the exponent of $n$ is at most $(20\sqrt6/3+o(1))\sqrt{\log d}$. For $X/A\to\infty$, even the optimal product has leading coefficient $10\sqrt6$. This lower bound concerns only products of these recursion factors through zero. It puts no lower bound on diameters or on [arguments using different splitting estimates][other].

The [integer replay](products.py) minimizes the products by dynamic programming and checks both estimates without floating point. It covers all $1\le d\le n\le64$ and fifteen larger pairs around powers of two. Its fixed comparison uses the initial $R,d$ throughout. The proof above assumes Theorem 2.6 and the geometric reduction. We did not rebuild Lean.

~~~sh
python3 -B products.py | diff -u products.log -
~~~

[Output](products.log).

[prior]: https://github.com/Deicyde/crypto-notes-audit/blob/cf96e83efd359223a916941dd84441d56e16e2cb/proof-scope/Costs.md#L57-L100
[other]: https://github.com/Deicyde/crypto-notes-audit/blob/cf96e83efd359223a916941dd84441d56e16e2cb/proof-scope/Rounds.md#L1-L12
[goal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Statements.lean#L23-L29
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Recursion.lean#L16-L42
[rec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Statements.lean#L43-L49
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/LayerSystems.lean#L24-L52
[zero]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/LargestLength.lean#L28-L41
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/layers.tex#L68-L89
[diam]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Main.lean#L15-L24
