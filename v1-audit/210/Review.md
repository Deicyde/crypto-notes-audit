# Note 210 · Do the two larger exponents leave a gap in the inverse theorem?

**No. The weaker intermediate statements can admit different witnesses, even for the constant function one. Both printed bounds follow by a separate argument.** Neither exponent is specified in [Theorem 1.1][main]. That theorem requires some exponent independent of dimension. The difference is [disclosed in the project's proof guide][guide].

| Step | Paper | Lean | Bound verified below |
| --- | ---: | ---: | ---: |
| Make the trilinear form symmetric, any prime | [577][sympaper] | [584][symlean] | 73 |
| Make a symmetric form integrable, prime two | [97][balpaper] | [104][ballean] | 3 |

These are exponents on the correlation measure at the **individual step**. Smaller is stronger. The first improvement uses the source's subspace estimates. The second has an independent proof, including a sharp rank estimate. We make no claim that 73 or 3 is optimal.

## Exactly what is compared

Let $G=\mathbb F_p^n$, let $\omega=e^{2\pi i/p}$, and let $|f|\le1$. For a trilinear form $T$ write

$$
W(T)=\mathbb E_{x,a,b,c}
\Delta_c\Delta_b\Delta_a f(x)\,\omega^{-T(a,b,c)}.
$$

This is [Lean's twisted₃][normal] and the [eighth power of the paper's norm][power]. It lies in $[0,1]$. The same exponent compares two norms or their eighth powers. In the notation [Large][large], putting $r=-\log_p W(T)$ when $W(T)>0$ turns the conclusion with multiplier $C$ into $W(T')\ge W(T)^C$. If $W(T)=0$, the zero form suffices.

**Concrete separation.** Work over two elements with $f=1$. Take

$$
T(a,b,c)=a_1b_1c_2+a_1b_2c_1+a_2b_1c_1.
$$

This is symmetric. The average over $c$ is one when $a_1b_1=0$ and $a_1b_2+a_2b_1=0$, and zero otherwise. Eight of the 16 choices of the first two coordinates of $a,b$ qualify, so $W(T)=1/2$. However $T(e_1,e_1,e_2)=1$ and $T(e_1,e_2,e_2)=0$. No circle-valued phase has this third derivative divided by two. Indeed the additive difference operator satisfies $D_a^2=-2D_a$ on this group, so $D_a^2D_b=D_aD_b^2$.

For a candidate output on $j$ coordinates use $D_j(a,b,c)=\sum_{i=1}^j a_i b_i c_i$. It is symmetric and satisfies the repeated-direction identity. Each independent coordinate contributes $3/4$ to its average, giving the exact comparisons

$$
2^{-104}<(3/4)^{240}<2^{-97},\qquad
2^{-584}<(3/4)^{1400}<2^{-577}.
$$

At $r=1$, the first candidate passes the formal output conditions of Lemma 9.4 and fails the printed threshold. The second does the same for Proposition 9.3. These are tests of the possible witnesses. Neither proof is obliged to return these forms. In fact the zero form gives value one on both examples.

## A bound for changing one argument

Suppose $T(a,b,c)=R(a,b,c)+\lambda_{ab}(c)$, where all the linear functionals $\lambda_{ab}$ belong to a fixed set $\Lambda$ of size $q$. Then

$$
W(T)\le q W(R).
$$

For each $a,b$, put $h_{ab}=\Delta_b\Delta_a f$. Averaging first over $x,c$ expresses $W(T)$ as the average of the nonnegative quantities

$$
\left|\mathbb E_x h_{ab}(x)\,\omega^{-R(a,b,x)-\lambda_{ab}(x)}\right|^2 .
$$

Bound each by the sum over all $\lambda\in\Lambda$. For **fixed** $\lambda$, expand the square and average over $a,b$ first. The result is

$$
\mathbb E_c\,\omega^{-\lambda(c)}
\underbrace{\mathbb E_{x,a,b}\Delta_b\Delta_a(\Delta_c f)(x)
             \,\omega^{-R(a,b,c)}}_{\text{nonnegative}} .
$$

The inner average is [twisted₂][normal] for the bilinear form obtained by fixing $c$. It is itself an average of squared magnitudes. Taking real parts thus bounds the display by its value at zero frequency, $W(R)$. The order matters. There need be no pointwise bound by the zero frequency for a particular $a,b$. Derivatives commute, so the same argument works in each slot.

Let $\pi$ project onto a subspace of codimension $s$. Replace the three arguments of $T$ by their projections one at a time. At each step the difference in the changing argument is a functional vanishing on that subspace. Its annihilator has size $p^s$. Therefore

$$
W(T)\le p^{3s} W(T\circ(\pi,\pi,\pi)).
$$

[Lean's two symmetry subspaces][symlean] each have codimension at most $12r$. Their intersection has codimension at most $24r$, and on it two transpositions generate full symmetry. Projection gives $W(T')\ge p^{-73r}=W(T)^{73}$. This replaces the loss in [the formal projection step][projection]. The very same calculation with the [binary kernel of codimension at most $4r$][ballean] already gives exponent 13 in place of 97 or 104.

**Can the projection estimate itself be improved?** The factor $p^3$ for a single lost coordinate is asymptotically sharp even on genuine cubic phases. Put $x=(s,u)$ with $u\in\mathbb F_p^{2m}$ and let $f(x)=\omega^{sQ(u)}$ for $Q(u)=\sum_{i=1}^m u_{2i-1}u_{2i}$. Its polarization $B(u,v)=Q(u+v)-Q(u)-Q(v)$ is nondegenerate in every characteristic. Take the third derivative form

$$
T((s,u),(t,v),(w,z))=sB(v,z)+tB(u,z)+wB(u,v).
$$

Then $W(T)=1$. Projecting off the first coordinate kills $T$. Averaging over the last direction gives $W(0)=\Pr[B(u,v)=0,\ sv+tu=0]$. The case $s=t=0$ contributes $p^{-2}(p^{-1}+(1-p^{-1})p^{-2m})$. For every other fixed $s,t$ the vector equation alone has probability $p^{-2m}$. Thus $W(0)\to p^{-3}$. This tests the projection inequality. Such a symmetric $T$ does not need symmetry repair in the first place.

## A separate binary check

Here $T$ is symmetric. The obstruction
$K(a,b)=T(a,a,b)+T(a,b,b)$ is bilinear by cancellation of the two mixed terms, and alternating. Write its rank as $2s$ and put $M=2^s$. We claim

$$
M W(T)\le1.
$$

By repeatedly splitting off a pair $e_i,f_i$ with $K(e_i,f_i)=1$ and passing to its orthogonal complement, use coordinates in which $K$ consists of $s$ such pairs and a zero block. The bound is sharp for every $s$. Take $f=1$ and sum independent copies of the two-coordinate example on $s$ disjoint pairs. Both ranks and the exponents of $1/2$ add.

**Proof of the rank bound.** Substitute $c=a+z$ in the cube average. At fixed $z$ put $g(x)=f(x)f(x+z)$ and $B(a,b)=T(a,a,b)+T(a,b,z)$. The [eight factors][substitute] combine into $\overline{g(x)}g(x+a)g(x+b)\overline{g(x+a+b)}$. Also $B+B^\top=K$. Define unitaries on functions with the normalized inner product by

$$
(U_a g)(x)=(-1)^{B(a,x)}g(x+a).
$$

Averaging over $x,b$ gives $W(T)=\mathbb E_z\mathbb E_a|\langle U_a g,g\rangle|^2$. The products $U_aU_b$ are scalar multiples of $U_{a+b}$ and commuting the two operators introduces the sign $(-1)^{K(a,b)}$.

For fixed $z$, the $U_{e_i}$ commute. Multiply each by a unit scalar so that its square is the identity. Decompose $g=\sum_\alpha g_\alpha$ into the simultaneous eigenspaces with eigenvalues $(-1)^{\alpha_i}$, indexed by the $M$ binary strings $\alpha$ of length $s$. Write $m_\alpha=\|g_\alpha\|_2^2$, so $\sum m_\alpha\le1$.

Fix a vector in the zero block. Add $\sum_i\beta_i f_i$ to obtain $u$. The operator $U_u$ shifts eigenspace $\alpha$ to $\alpha+\beta$. For $a=u+\sum_i t_i e_i$, its matrix coefficient against $g$ is, up to a common phase,

$$
\sum_\alpha (-1)^{t\cdot\alpha}\langle U_u g_\alpha,g_{\alpha+\beta}\rangle .
$$

Averaging the squared magnitude over $t$ kills the cross terms. Cauchy–Schwarz bounds what remains by $\sum_\alpha m_\alpha m_{\alpha+\beta}$. Averaging over $\beta$ gives $(\sum m_\alpha)^2/M\le 1/M$, uniformly in the fixed vector and $z$. This proves the claim.

**Repair.** In these coordinates add the two-coordinate form from the example on each of the $s$ pairs. Each summand has precisely the corresponding plane as its obstruction. The resulting $R$ is symmetric and has zero obstruction. In the last argument the total change uses only the $2s$ paired coordinates. The one-argument estimate gives $W(T)\le M^2 W(R)$. Together with $MW(T)\le1$ this gives

$$
W(R)\ge W(T)^3.
$$

The [integration lemma][integrate] now applies. Its coordinate construction can also be read directly. The coefficient of an ordered triple of indices depends only on its support by symmetry and the repeated-direction identity. For each nonzero coefficient on a support of size one, two or three take the product of its bits divided by eight, four or two, respectively, and sum modulo one. The [resulting third derivative][digits] is $R/2$ and every fourth derivative vanishes. The [last binary step][binary] uses the inverse theorem for $U^3$ after removing this phase. In the [odd case][odd] only the symmetry step is shared. Both conclusions still have a dimension-independent exponent.

## Evidence and limits

[Balance.lean](Balance.lean) checks the two strict numerical separations, the plane identities and the repeated-difference obstruction. It also checks the finite Parseval and orbit estimates given character orthogonality and inner product bounds, the fixed and selected frequency inequalities given the nonnegative energies, and the final power comparisons. The identifications with the cube averages, simultaneous eigenspace argument, projection and integration are written proofs. No full upstream build was performed.

[The exact finite check](tables.py) tests every symmetric form on three binary coordinates and functions with values zero or an eighth root of unity, using the following reductions.

* Affine changes of variables preserve the average with the directions transformed linearly. They permute the forms and correcting pairs. All 1,344 affine permutations give ten support classes.
* Fill missing phase values arbitrarily and write the exponents modulo eight in the squarefree monomial basis by triangular interpolation. Ignore the constant, remove all linear coefficients, reduce the three quadratic coefficients modulo two and the cubic one modulo four. The seven phase generators checked on every cube translate the form by a balanced tensor. This preserves its obstruction and translates each corrected tensor by the same amount. There are 32 remaining phase choices per support.
* The calculation sums twice the real parts in $\mathbb Z[\sqrt2]$. It checks 1,720,320 choices of representative, unbalanced form and correcting pair. This covers 44,079,842,304 function and form pairs by symmetry, including the already balanced cases where the repair is the identity. The high-dimensional examples use the product formula and exact integer powers. For the projection example at $m=1$ we also check all 4,096 binary and 531,441 ternary cubes, including repeated directions.

Run from this directory with the pinned Mathlib dependencies on LEAN_PATH. Compare the [Lean transcript](Balance.log) and [finite results](tables.log).

    lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Balance.lean
    python3 -I -B tables.py

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Statements.lean#L14-L26
[guide]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/README.md#L38-L48
[sympaper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/cubic.tex#L43-L53
[balpaper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/cubic.tex#L79-L103
[symlean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Forms/Symmetry.lean#L92-L109
[ballean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Forms/Symmetry.lean#L125-L151
[large]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Background/Averages.lean#L61-L65
[normal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Correlation/Twisted.lean#L22-L51
[power]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/trilinear.tex#L25-L33
[projection]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Correlation/Twisted.lean#L197-L210
[substitute]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/cubic.tex#L89-L102
[integrate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Forms/Integration.lean#L136-L151
[digits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/cubic.tex#L105-L123
[binary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/InverseU4.lean#L101-L118
[odd]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/InverseU4.lean#L78-L91
