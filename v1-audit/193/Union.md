# Note 193 · Can the same lift account for both errors?

**Yes. The proof survives even if every failed lift is counted just once.** The [paper][sofic] already allows for overlap by bounding the two error counts separately. We checked whether its dimension argument forces enough *distinct* failures to obstruct the approximate action. It does, with a stronger constant in the final fixed-point estimate.

Use the full hypotheses of [Theorem 6.1][count]. There are $N=|G||J|$ lifts. For each triangle $g$, write $\pi_g$ for the permutation taking [the starting sheet to the final one][lift]. Put

* $O=\{(g,j):\pi_g(j)\ne j\}$, the open lifts,
* $L=\{(g,j):\delta\beta(g,j)\ne\varphi(g)\}$, the lamps left on,
* $U=|O\cup L|$, the number of distinct failures.

Let $H$ count, over all $g$, the cycles of $\pi_g$ of length at least two that contain no lamp error. We obtain

$$
U-H\ \ge\ \frac{119}{1024}N .
$$

For a true cover this gives the required $|L|>N/9$. On an approximate cover the number of pointwise disagreements after doubling the sheets is exactly $2U$. An open path ends on the wrong sheet for both starting bits, even if the bit is also wrong.

## Charge both errors to one system of equations

Use the [self-dual line codes][line] $V_i$, their intersection $C$, and $d_{ik}=\dim(V_i\cap V_k)$. The [first two vertex estimates][read] give $d_{12}\ge\rho_{12}N$ and $d_{23}\ge\rho_{23}N$.

At the third corner take an independent local codeword $\Psi_{v,l}$ for each type-31 vertex and sheet. By the [vertex bounds][rho] the family space has dimension at least $\rho_{31}N$. Its [two readings][third] are

$$
f(g,j)=\Psi_{gU_{31},j}(g), \qquad b(g,j)=f(g,\pi_g(j)).
$$

The first reading is injective in the family and lies in $V_1$. The second lies in $V_3$. Impose $f=b$ and require $f$ to vanish on $L$. On a cycle of length $\ell$ meeting $L$, setting all $\ell$ entries to zero does both jobs. On a cycle disjoint from $L$, just $\ell-1$ successive differences suffice. Clean fixed points cost nothing. This uses at most $U-H$ equations, regardless of dependencies among the coordinates. Their solution space maps onto a subspace $A\subseteq V_1\cap V_3$ of dimension $a\ge\rho_{31}N-U+H$.

Put $t=\dim(C\cap A)$. In the [dimension calculation][euler], $(V_1+V_2)\cap V_3$ contains $(V_2\cap V_3)+A$ of dimension $d_{23}+a-t$. Since $\dim(V_1+V_2)=N-d_{12}$ and $\dim(V_1+V_2+V_3)=N-\dim C$ by self-duality,

$$
d_{12}+d_{23}+a-N/2\ \le\ \dim C+t .
$$

For the reverse estimate let $S$ be the **initially** lit set, of size $N/8$. [Interpolation in the three coordinates][interp] makes restriction to $S$ injective on $C$. For $f\in C\cap A$ and $f'\in C$, the dot product on $S$ [equals the one on $L$][dot]. Indeed, in characteristic two the change is the sum of $\delta\beta\,ff'$ over all lifts. Each toggle is constant along its own lines, where the products sum to zero by self-duality. The dot product on $L$ vanishes by construction of $A$. Thus the restrictions of $C$ and $C\cap A$ are orthogonal in the nondegenerate ambient space $K^S$, giving $\dim C+t\le N/8$. This uses no nondegeneracy on the restricted code itself. Combining the inequalities gives the result since $\sum\rho_{ik}=3/4-9/1024$.

## Effect on the main conclusion

Let $a_0,b_0,h_0$ bound the error fractions of the involution, commutation and triangle equations on $n$ points. On the union $P$ of all two-cycles, the [pair correction](README.md) costs at most $b_0n$ per edge. Each corrected prefix permutes $P$, so each triangle fails on at most $(h_0+3b_0)n$ points there. Consequently $2U\le |G|(h_0+3b_0)n$ with $N=|G||P|/2$ when $P$ is nonempty. Outside $P$ every point is fixed or moved by $\tau^2$. Including the empty case,

$$
\frac{|\operatorname{Fix}(\tau)|}{n}\ \ge\ 1-a_0-\frac{h_0+3b_0}{119/1024}.
$$

For [Proposition 7.1][prop] all three errors are at most $1/200$, so the fixed fraction is at least $3917/4760$ (82.3%). The [finite soficity test][sofic] gives bounds $(2,2,3)/600$ and hence at least $30973/35700$, incompatible with its upper bound $1/600$. The original estimate already suffices.

## Independent check on actual labels

Restrict edge labels to depend on the edge's type and the two unchanged membership bits of the coordinates in $I$, allowing a separate toggle for each incoming sheet. This gives arbitrary labels on the twelve edges of the [octahedron][oct]. Each pattern $(a,b,c)$ occurs on exactly $|G|/8$ triangles by the [coordinate product][group]. Its path is $A_b\to B_c\to C_a\to A_b$ and only $111$ has target flip.

In this class $U-H\ge N/8$ is sharp. Represent each doubled edge by a real signed permutation matrix on the sheets, with a minus sign for each toggle. For each face let $R$ be the boundary product divided by the target $I_{\rm mat}$ or $-I_{\rm mat}$. Puncture the sphere once inside each face and retract onto its edges. The eight consistently oriented loops around the punctures, taken to one base point along disjoint arcs and suitably ordered, multiply to the identity. Hence the eight errors, up to conjugation and inversion, multiply to $-I_{\rm mat}$, since exactly one target is negative and central.

The rank of $I_{\rm mat}-R$ is unchanged by conjugation or inversion and is subadditive under products by $I_{\rm mat}-AB=(I_{\rm mat}-A)+A(I_{\rm mat}-B)$. The ranks therefore sum to at least $|J|$. A signed cycle contributes $\ell-1$ if the signs multiply to $+1$, and $\ell$ otherwise, since a fixed vector is determined by one coordinate and consistency around the cycle. This is at most its cost in $U-H$. Scaling by $|G|/8$ proves the claim. Identity labels with no toggles attain it. This sphere argument applies only to the restricted labels.

[The replay](cycles.py) checks binary equation ranks and both endpoints for all 50,362 signed permutations through six sheets. For two sheets it fixes a spanning tree by relabeling the pairs at each vertex and tests all $8^7$ remaining assignments. Relabeling preserves the number of failed lifts and the signed ranks. Overlap and $H$ can change, so the [counts](cycles.log) refer to these normalized assignments. Of these, 2,047,504 have overlap and 64 attain the minimum of two failed lifts out of sixteen. The general bound above is a written proof using upstream code properties. We did not rebuild Lean.

~~~sh
python3 -B cycles.py | diff -u cycles.log -
~~~

[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/count.tex#L4-L11
[lift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/extension.tex#L26-L46
[line]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/count.tex#L18-L28
[read]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/count.tex#L34-L46
[rho]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/vertex.tex#L19-L25
[third]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/CoverCount/LowerBound.lean#L68-L107
[euler]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/count.tex#L50-L59
[interp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/count.tex#L64-L72
[dot]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/CoverCount/UpperBound.lean#L60-L74
[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/sofic.tex#L4-L13
[sofic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/sofic.tex#L28-L42
[oct]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/extension.tex#L4-L8
[group]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/complex.tex#L4-L19
