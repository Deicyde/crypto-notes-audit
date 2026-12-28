# Note 193 · Can coordinated edge changes violate Theorem 1.2?

**Result.** The all-zero assignment in [the paper][count] leaves one eighth of the triangles in disagreement. There is a strictly better assignment for every permitted half-set and every nonempty finite cover. It saves exactly $2^{80}$ disagreements per sheet, a fraction $2^{-32}$ of all triangles. This is compatible with both [the paper's lower bound][main] and [Lean's NearlySharp][statement]. Neither asserts optimality of the zero assignment.

We also bound **every** assignment supported on at most two edge types, allowing different choices on each sheet, independently of the paper's dimension count. For $q=65536$ the minimum mismatch fraction in this class satisfies

$$
1/8-1/q \ \leq\ d_{\le 2}\ \leq\ 1/8-1/q^2.
$$

The lower end exceeds $119/1024$, hence also $1/9$. Any counterexample to the main bound would need all three types, even after adding any vertex coboundary (each vertex contribution cancels twice per triangle). No main theorem failure found.

## A better assignment on the actual complex

Use the [group law and right action][action], [coset edges][cosets], [lamp definition][lamp] and [modulo-two switches][switch]. Write

$$
m=q/2,\quad x=x_1,\quad y=\bar x_2,\quad t=x_3,\quad u=z_1,\quad v=z_4,\quad J=\bar I.
$$

The target bit is $[x\in I][y\in J][t\in I]$. Turn off type 3 and do nothing when $t\notin I$. For $t\in I$, toggle type 1 exactly on the plane $Av+Bu+Cy+D=0$, with $(A,B)\ne(0,0)$. All inputs to this rule are constant on that edge. Type 2 replaces $(y,u,v)$ by $(y+h,u+xh,v+x^2h)$ for all $h\in K$. Therefore

$$
a=A(v-x^2y)+B(u-xy)+D,\qquad P(x)=Ax^2+Bx+C
$$

are constant on a type 2 edge and the plane test is $a+P(x)y=0$. Each such edge contains one triangle per $y$.

| Case | Type 2 switch | Disagreements on that edge |
|---|---|---|
| $P(x)=0$ | Copy the constant plane bit | $m$ if $x\in I$, else zero |
| $P(x)\ne0$, $x\notin I$ | Off | 1 |
| $P(x)\ne0$, $x\in I$ | On iff $y_*=-a/P(x)\notin J$ | $m-1$ |

In the last row precisely the other members of the half containing $y_*$ disagree. Each choice minimizes that edge's count since the other option complements all $q$ bits.

Let $r$ be the number of roots outside $I$ and $s$ the number inside. Summing the table once per $x$ gives $(m-r)+(m-s)(m-1)+sm=m^2-r+s$. For each fixed $x,t$ there are $q^5$ triangles, hence $q^4$ type 2 edges. Pick two distinct elements outside $I$ and take $P$ monic with those two roots and $D=0$. This attains the best possible $r-s=2$ in this plane family. The total is

$$
m q^4(m^2-2)=q^7/8-q^5=2^{109}-2^{80}.
$$

Pull this assignment back under the cover map. [Each triangle has the same number of lifts and the switches agree with the simplicial coboundary][sheets]. Even changing type 3 alone afterward cannot help. Each such edge sees all $t$ and already agrees on the entire unmarked half.

## Independent lower bound for any two types

Fix a pair $ik$ among $12,23,31$ containing every enabled type. Partition triangles by their unique vertex of type $ik$. By [the cover definition][def] the incident faces at each lifted vertex are precisely a copy of those below. Only half of all triangles have the remaining coordinate in $I$. Call their vertices active. On an active [link][link], use $x=x_i$, $y=\bar x_k$, $u=z_i$ and, only for pair 12, $v=z_4$. By [the subgroup descriptions][groups] these coordinates range independently and uniformly. Indeed left translation of the subgroup shifts each free horizontal coordinate by a constant and then shifts the free central coordinates by functions of the horizontal ones. The [right action][action] identifies the two endpoints as

$$
(y,u,v),\qquad (x,u-xy,v-x^2y)
$$

with the last entry omitted for the other two pairs. These invariants identify whole cosets since each fiber has size $q$.

Give each endpoint its switch sign $f$ or $g$ (minus one for on). Let $H(x,y)=(-1)^{[x\in I][y\in J]}$. The average $S$ of $Hfg$ over link edges gives disagreement $(1-S)/2$. Expand both signs in the central coordinates using normalized additive Fourier coefficients, with $\chi$ any fixed nontrivial additive character of $K$. The functions $u\mapsto\chi(Bu)$ are an orthonormal basis by orthogonality and cardinality. All characters here are real.

**Constant frequency.** Let $U,V$ be the respective sums of squared nonconstant coefficients averaged over $y,x$. Sort the magnitudes of the two half-means of the constant coefficients on each side as $a\ge c$ and $b\ge d$. By Parseval and averaging squares, $U\le1-(a^2+c^2)/2$ and $V\le1-(b^2+d^2)/2$. Of the four signed products contributing to $4S_0$, at least one must be negative unless a product vanishes, since the four signs of $H$ multiply to minus one. Subtracting twice the smallest magnitude gives

$$
4S_0\le ab+ad+cb-cd\le 2-(1-ac)(1-bd)\le 2-UV.
$$

For the middle inequality replacing $(a,c)$ by $(1,ac)$ increases the expression by $(1-a)(b+d-c(b-d))\ge0$. Do the same on the other side.

**Other frequencies.** Orthogonality pairs equal frequency indices $\lambda=(B,A)$. The contribution for each nonzero index is

$$
\mathbb E_x g_\lambda(x)\,\mathbb E_y f_\lambda(y)H(x,y)\chi((Bx+Ax^2)y).
$$

For the other pairs set $A=0$. Split the outer average according to membership in $I$. The inner average samples the Fourier transform of one of two equal-norm functions, $f_\lambda$ or $f_\lambda(-1)^{[y\in J]}$. Each frequency is sampled at most twice per half since the polynomial is nonconstant of degree at most two. By Parseval the mean square of the inner average is at most $(4/q)\mathbb E_y f_\lambda(y)^2$. Cauchy–Schwarz in $x$ and then in the frequency index gives

$$
S\le 1/2-h^2/4+2h/\sqrt q\le 1/2+4/q,\qquad h=\sqrt{UV}.
$$

Active links account for half of all triangles, giving the claimed global lower bound. For pairs 23 and 31, multiplicity one replaces $4/q$ by $2/q$ in the mean square bound, improving the global lower bound to $1/8-1/(2q)$. A third edge sign can depend on the entire link edge and this factorization then need not hold.

## Reproduction and limits

Run `python3 -I -B edges.py` with Python 3.10+ and compare [output](edges.log). It counts directly for all six half-sets and all 240 allowed plane tuples per half-set over four elements, plus two selected witnesses over sixteen. At the actual field size it checks field arithmetic, the involution and all first coordinates for one half-set, using the derived counts for the remaining coordinates.

Run `lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Switch.lean` with the pinned Mathlib environment and Lean 4.34.1. [Twelve axiom reports](Switch.log) cover the plane identities, root bound, bit and counting lemmas, magnitude inequality and numerical comparisons. These are standalone lemmas. The link identification, cover argument, Fourier analysis and assembly above are handwritten. We did not enumerate the full complex, determine the exact unrestricted minimum or check approximate covers with this argument.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/intro.tex#L23-L29
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/count.tex#L2-L11
[action]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/complex.tex#L4-L19
[groups]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/complex.tex#L21-L35
[cosets]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/complex.tex#L42-L44
[link]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/complex.tex#L75-L81
[lamp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/extension.tex#L2-L9
[switch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/extension.tex#L30-L36
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Definitions.lean#L102-L122
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Statements.lean#L57-L63
[sheets]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/TrueCovers.lean#L70-L130
