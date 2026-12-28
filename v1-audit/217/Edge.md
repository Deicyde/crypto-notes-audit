# Note 217 · Can the two worst cases occur together?

**The direction estimate remains valid with $41/20$ in place of $12$.** This gives a coefficient of **9** in both parts of [Theorem 1.1][claim]. The argument below works for every [admissible law][law], including dependent exponents. It checks a possible obstruction to combining the two estimates in the proof. The hyperplane with the largest quotient can miss **every** edge in the direction being tested.

## Two choices of hyperplane

Fix direction $i$ and use [the paper's perturbation and sampling][sampling]. Write $I(P)$ for its [directional influence][influence], $X=\mathbb E I(P_k)$ and $S(k)$ for the probability of seeing a sliced edge in that direction given $k$. We need to bound $Y=\mathbb E[1_{\{k>0\}}S(k)]$, with $k>0$ meaning every exponent is positive. The case of no sliced edges is immediate.

For each positive $k$, put $P=P_k$, $Q_h=P_{k-e_h}$ and choose $g$ maximizing

$$
R_h=|w_{h,i}|\frac{\|Q_h\|}{\|P\|},\qquad R=R_g>0,
$$

breaking ties by least index. Assign each sliced **unordered** edge to one plane $h$ that slices it, independently of $k$. Let $A$ be the sum over the assigned edges $ab$ of $2(Q_h(a)-Q_h(b))^2/\|Q_h\|^2$, and put

$$
x=I(P)/2,\qquad y=I(Q_g)/2.
$$

There are three budgets. Summing with the original mass on positive vectors only, the totals for $x,y,A$ are at most $X/2,X,2X$ respectively. The second uses [injectivity of the least maximizing choice][choice]. That argument compares any two positive source vectors and never uses the exceptional threshold. For the third, fix the edge first. Subtracting its fixed $e_h$ is injective, and [the mass increases by a factor of at most two on reversing this step][law]. Now sum over edges.

For a concrete test take the five forms on the three-cube

$$
1-2z_1,\quad 1+100z_1,\quad 101-100z_1,\quad 1-2z_2,\quad 1-2z_3 .
$$

They cover every edge. At $k=(2,1,1,1,1)$ the product is constant in direction 1. The only cutter there has squared score four, while the two noncutters involving $z_1$ tie at $51\,010\,000/10\,201$. This is a positive-probability draw. Charging a sliced edge as if the maximizing plane sliced it would be invalid. The proof keeps the assignments separate.

## The two energies constrain each other

Put $t=\max(0,S(k)-x)$. On an edge assigned to $h$, write $a,b$ for the values of the form and $p,q$ for the values of $Q_h$. Since $ab<0$,

$$
(ap)^2+(bq)^2\le(ap-bq)^2+(a-b)^2(p-q)^2/8.
$$

Indeed $2abpq\le(-ab)(p-q)^2/2$ and $-4ab\le(a-b)^2$. Sum over the assigned edges and use $R_h\le R$. This gives $t\le R^2 A/16$.

There is more information in the [quotient estimate][slab] if we retain the sign of the product. Set $u=1-x$ and $v=1-y$. On each edge, ordered from bit zero to bit one, with $Q=Q_g$,

$$
w_{g,i} Q_0 Q_1=P_1Q_0-P_0Q_1.
$$

Normalize the two vectors $P,Q$ separately to unit norm. In the orthonormal coordinates $(P_0+P_1)/\sqrt2,(P_1-P_0)/\sqrt2$ across the edges, the two parts have squared norms $1-x/2,x/2$. The corresponding numbers for $Q$ are $1-y/2,y/2$. The determinant pairs opposite parts. Summing and applying Cauchy–Schwarz gives

$$
\frac{R|v|}{2}\le F=\sqrt{(1-x/2)y/2}+\sqrt{(1-y/2)x/2},
\qquad 2F^2=1-uv+\sqrt{(1-u^2)(1-v^2)} .
$$

In particular $4tv^2\le A F^2$. This constraint detects why the two local estimates cannot both be worst on the same draw.

## A rational bound

We claim $t\le 5y/4+3A/20$. Only $t>5y/4$ needs a proof. Then $0<t\le u\le1$ and $s=5y/(4u)\in[0,1]$, so $v=1-4us/5$. On this unit square the following two polynomials are positive.

$$
H=\frac65 v^2-(1-s)(1-uv),\qquad
G=H^2-(1-s)^2(1-u^2)(1-v^2).
$$

The [exact certificate](edge.py) expands $125 H$ and $125^2 G$ in the bidegree $(4,4)$ Bernstein basis. On each axis the coefficient of index $j$ for a monomial of degree $a$ is $\binom ja/\binom4a$. Bisect both axes by midpoint subdivision until all coefficients in a box are positive. This suffices because the basis functions are nonnegative and sum to one. The calculation uses integers and terminates with seven boxes for $H$ and 25 for $G$.

Thus $2(1-s)F^2\le 6v^2/5$. Since $v\ge1/5$ and $4tv^2\le AF^2$, we have $F>0$ and

$$
t-5y/4\le t(1-s)\le \frac{3tv^2}{5F^2}\le\frac{3A}{20}.
$$

Adding the three budgets yields $Y\le(1/2+5/4+3/10)X=41X/20$. By [the influence bound][influence] and [conditioning][finish], the expected incident count conditioned on positive exponents is at most $2624/315$ times the expected sum of exponents. This is less than nine times that sum when its expectation is positive. The paper's coin law now gives part (a) with nine.

For part (b), if $64m\le n$, use the same comparison of logarithms as the paper. If $64m>n$ and $n\ge129$, then $9\lceil\log_2 n\rceil\ge72$. For $3\le n\le128$ one plane cuts at most $\sqrt n$ edges per vertex on average. To see this, reflect coordinates to make its sign function $f\in\{-1,1\}$ increasing. On a uniform vertex $z$ the average count equals $\mathbb E[f(z)\sum_i(2z_i-1)]$ by pairing endpoints. Cauchy–Schwarz gives the bound. Hence full coverage requires $m\ge\sqrt n\ge n/(9\lceil\log_2 n\rceil)$ throughout this range.

## Sharpness checks

* On the three coordinate cuts $1-2z_i$ with exponents $(2,1,1)$ the edge estimate is exact in direction 1, with $t=1,R=2,A=4$.
* In direction 1 take forms with endpoint pairs $(1,-r^2)$ and $(r,1)$, with $r>1$, and add the coordinate cuts for the other two directions. All exponents are one. The first plane maximizes the score, $R=r+1/r$ and $I(Q_g)=2-4/R$. At $r=2+\sqrt3$, equality holds in $I(Q_g)\ge3/2-8/R^2$. But then $I(P)=3$ and $t=0$. Both local bounds are therefore individually sharp on genuine covers.
* If one keeps just the three budgets and the pointwise bounds $0\le S\le1$, $t\le R^2A/16$, $R|v|\le 2F$, the best possible ratio lies between **2.0484 and 2.05**. Use two abstract rows with $S=1$. The first has weight one, $x=0.036$, $y=0.62256$, $A=2y$, $R^2=16(1-x)/A$. The second has weight $y/2-x$ from the first row and values $(x,y,A,R)=(1,0,0,1)$. All three budgets are tight for $X$ equal to the first row's $y$, and normalizing all weights and $X$ together preserves the ratio $15941/7782$. This last lower test is for the scalar inequalities alone. It makes no claim that a cube realizes those rows.

Run `python3 -I -B edge.py` and compare [the transcript](edge.log). The script checks the certificate, the abstract rows and the cube calculations with rational inputs, including two approximations to $2+\sqrt3$. The determinant argument and the application to arbitrary laws are written proofs.

[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/intro.tex#L13-L19
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Definitions.lean#L71-L84
[sampling]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L14-L25
[influence]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L5-L12
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L55-L67
[slab]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L57-L61
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L73-L80
