# Note 195 · The same quotient groups can give different limits

**Theorem 1.2 and Corollary 6.1 survive the orientation check.** The instruction to invert the group elements in the [topological proof][top] matters. On an eight-sheet cover, the original system over the 64-element field has **2,177** independent solutions. Reversing its shifts gives only **1,089**. After the paper’s change of scalars, those counts correspond to third Betti numbers **13,062** with the instructed inversion and **6,534** if it were omitted. On one residual tower the normalized third Betti number tends to a limit of at least one with the stated convention. It tends to zero with the reversed convention.

Equivalently, the [same printed matrix][matrix] has different limits along two residual chains with **isomorphic quotient groups at every stage**. The isomorphisms commute with the maps between levels and identify the undirected Cayley graphs for the given free basis. They reverse the generators, so they do not preserve the directed labels used by the matrix.

## Why the orientation is a real test

The [definition][map] makes a group element $s$ act by $f(g)\mapsto f(gs)$. In the cellular construction, send a cell on sheet $t$ to its boundary term on sheet $ts^{-1}$. Its contribution at $g$ then comes from $t=gs$, exactly as needed. Attaching it at $ts$ would instead read $f(gs^{-1})$.

For the [grid][basis], $H$ is free on $\gamma_{ab}$ for nonzero $a,b$ in $F=\mathbb F_q$, where $q=h^2$, $d=2h$, $h$ a power of $p$ greater than $2p$. On either coordinate axis $\gamma_{ab}=1$. Let $\iota$ be the automorphism inverting each free generator. On a word this automorphism preserves the order of the letters. It agrees with entrywise group inversion on the support of this particular matrix because only generators and the identity occur. Thus reversing the convention at a normal subgroup $D$ gives the original nullity at $\iota D$.

## Two finite counts

Fix $m\ge1$ and $r=p^m$. In the group $Q$ of upper unitriangular three by three matrices over $\mathbb Z/r$, put $x=I+E_{12}$ and $y=I+E_{23}$. These generate the $r^3$ elements of $Q$. The element $z=xy^{-1}x^{-1}y=I-E_{13}$ generates its center of order $r$.

Partition the nonzero column indices into $A_0,A_1$ and the nonzero row indices into $B_0,B_1$, each part of size at least $d+1$. This fits since $h\ge8$. Keep these partitions fixed. On $A_i$ set $X_a=x^i$ and on $B_j$ set $Y_b=y^j$. Send the free generator $\gamma_{ab}$ to $X_aY_b$. This is onto since both $x$ and $y$ occur separately. Call the kernel $T_m$. The images of the axis labels remain the identity.

Write $C_t(a,b)$ for the value of column $a$ on sheet $t$ and $R_t(a,b)$ for that of row $b$. They are polynomials in $b$ and $a$, respectively, of degrees at most $d$. With $s_{ab}$ the sheet multiplier, the equation is
$$
C_t(a,b)=R_{t s_{ab}}(a,b).
$$

On $A_0\times B_0$ both sides give a single polynomial $P_t(a,b)$ of degree at most $d$ in each variable. Interpolate on $d+1$ rows and columns, then use uniqueness along each line. The strips through this rectangle now determine every nonzero-index line.

| Multipliers at nonzero indices | Column value | Row value |
| --- | --- | --- |
| $X_aY_b$ | $P_{tX_a}(a,b)$ | $P_{tY_b^{-1}}(a,b)$ |
| $Y_b^{-1}X_a^{-1}$ | $P_{tX_a^{-1}}(a,b)$ | $P_{tY_b}(a,b)$ |

The column with $a=0$ and the row with $b=0$ are determined on $B_0$ and $A_0$ respectively, giving $P_t(0,b)$ and $P_t(a,0)$. In either convention the remaining axis conditions are exactly invariance of $P_t(a,0)$ under $t\mapsto tx$ and of $P_t(0,b)$ under $t\mapsto ty$. Each identity extends from more than $d$ points. The constant coefficient is therefore common to all sheets.

In the first row of the table all other equations hold automatically. In the second row, $A_1\times B_1$ requires $P_{tx^{-1}}=P_{ty^{-1}x^{-1}y}$ by interpolation, or $P_u=P_{uz}$. Conversely, the table gives solutions from every family satisfying these conditions. So the numbers of independent coefficients are

$$
\begin{aligned}
\dim\ker M_{T_m}&=1+2dr^2+d^2r^3,\\
\dim\ker M_{\iota T_m}&=1+2dr+d^2r^2=(dr+1)^2.
\end{aligned}
$$

The three contributions are the constant, the two lists of pure powers and the mixed powers. In the reversed case the sheet index first descends to $Q/\langle z\rangle$.

## Making both chains residual

The $T_m$ alone lose many words forever. Put $D_m=T_m\cap N_{m+1}$, where $N_j$ are the [congruence kernels][chains] and $N_2=H$. Their [residual chain][residual] already has $p$-power indices. Reduction from level $m+1$ to $m$ is compatible with the two chosen generators. Both $D_m$ and $\iota D_m$ are descending chains of normal subgroups in $H$ of $p$-power index, with trivial intersection. The map induced by $\iota$ identifies their quotient towers. At $m=1$ we have $D_1=T_1$. For $p=2,h=8$ the formulas give $1+2\cdot16\cdot4+16^2\cdot8=2177$ and $33^2=1089$.

Write $\nu$ for normalized matrix nullity over $F$. By [monotonicity for the matrix on $H$][mono],
$$
0\le\nu(\iota D_m)\le\nu(\iota T_m)=(dr+1)^2/r^3\longrightarrow0.
$$

For the other direction let $B=H/N_{m+1}$. Congruence solutions vanishing above both axes have dimension at least $|B|$. Indeed the [one-degree improvement](../../grid-covers/Degree.md) extends arbitrary data on the whole fiber at $(1,1)$ in line degree $d-1$. Multiply by $ab$ to kill both axes without changing that data or exceeding degree $d$. The extension at $(1,1)$ follows from the one at the origin by left translation. This is a written strengthening of [Proposition 5.1][many]. It uses the corrected shift in [finding 62](../../statement-comparisons/Shift.md).

Now take one such congruence solution $f_t$ independently for each $t\in Q$. On product sheets $B\times Q$, use the column of $f_{tX_a}$ at nonzero $a$ and the row of $f_{tY_b^{-1}}$ at nonzero $b$. Use zero for the two axis lines. At an interior crossing the row is on label $tX_aY_b$, so both lines read the very same solution $f_{tX_a}$, with the original congruence shift on $B$. Every line can be recovered by undoing its permutation of $Q$. This gives at least $|B|\cdot |Q|$ independent solutions.

The joint image need not be the full product. Under the right action of $H$ each orbit has stabilizer $D_m$, so each is a copy of $H/D_m$. The equations split over these orbits. Each orbit thus has the same number of solutions per sheet. The lower bound on the full product gives $\nu(D_m)\ge1$. Monotonicity gives convergence. The matrix argument uses normality in $H$ throughout. See also the [separate check of finding 55](../../audit-dec27/ring195/README.md) on irregular covers.

### Check on the one-degree saving

Here is a short way to recheck that input to the lower bound at each fixed congruence level $j=m+1$. Work modulo $z^j$ in the [matrix representation][basis], viewed as linear maps on $F^{2j}$. Interpolate any function on the origin fiber by a polynomial $\varphi$ of total degree $D$ in the entries. The group elements are distinct matrices and the field is finite.

Use the [finite factorization](../../grid-covers/Degree.md) with $k=2hjD+1$, $P=q^k$. In one line direction write $X$ for the line coordinate and $Y$ for the transverse one. Let $u(T)=I+T^e E$ be the step along the line and $v(T)=I+T^f F_0$ the other step. Both constant matrices are divisible by $z$ and square to zero. For rows take $(e,f,s)=(h,1,0)$ and for columns $(1,h,1)$, so $2eq^s=df$.

Form the common product by multiplying the factors $u_1(x^{q^i}-x^{q^{i+1}})u_2(y^{q^i}-y^{q^{i+1}})$ in decreasing order from $i=k-1$ to zero. Telescoping writes this product as $u(-X^P)V$ with

$$
V=\left(\prod_{i=k-1,\ldots,0} u(X^{q^{i+s}}) v(Y^{q^i}-Y^{q^{i+1}}) u(-X^{q^{i+s}})\right)u(X).
$$

At a point of position $(a,b)$ evaluate $\varphi$ on $g$ times this common product, reduce modulo $x^P,y^P$ and substitute $(-a,-b)$. The replacement by $V$ is valid modulo $X^P$ at each fixed group element. **Translate only $V$**, for which $V(X+t,Y)=u(t)V(X,Y)$ holds exactly.

A monomial $X^aY^b$ of $\varphi(gV)$ satisfies $a\le db+eD$. Indeed a nonidentity term in a conjugated factor contributes at most $2eq^{i+s}$ to $a$ and either $fq^i$ or $fq^{i+1}$ to $b$. Each such term consumes at least one power of $z$, so each entry uses at most $j-1$ of them. Consequently the sum of base-$q$ digits of $b$ is at most $h(j-1)D$, even after carries. If $b<P$ and $a\ge dP$, then $P-b\le eD/d\le hD$. Complementing the $k$ digits of $P-1-b$ would give digit sum at least $k(q-1)-hD>h(j-1)D$, impossible.

Thus the polynomial in $X$ after truncating in $Y$ and evaluating the transverse coordinate has degree below $dP$. The [paper's final extraction][extract] keeps only powers $X^{iP}$ and sends them to $t^i$, so the line degree is at most $d-1$ in both directions. The common product is the identity at the origin. This proves the required extension and checks exactly where the shift convention enters.

## Back to the stated results

* [Passing to the prime field][transfer] multiplies the dimensions by $[F:\mathbb F_p]$. Extending from the prime field to any field of characteristic $p$ preserves those dimensions. The two limits stay separated, as required in the [formal statement][main]. The paper's [third family][third] separately supplies arbitrarily small positive limits. The positive-limit chain cannot be [cofinal][cofinal], since the minimum limit is zero. Cofinality is preserved by every automorphism of $H$, so the chain with zero limit here also fails to be cofinal.
* In the paper's complex, for an $a\times b$ prime-field matrix with normalized nullity $v$, the third and second Betti numbers per sheet are $v$ and $v+a-b$. [Lean uses a different complex][complex] and proves a cover-independent additive constant in each dimension. Its [short equations][terms] read the correct translate $g\omega$. The [homology count][count] uses the relations among those equations for degree three. Constant offsets preserve the difference of limits required by [Corollary 6.1][betti]. The [choice of covering space][cover] does not alter the numbers.
* Isomorphic Cayley graphs here do not force the matrix incidence graphs in Corollary 6.2 to be isomorphic. The latter retain the orientation in the incidence rule. For [finding 49][weights] the constructed weight is bounded on **all** pairs, including nonedges, by the [explicit estimate][weighted].

## Reproduction and limits

Run `python3 -B orientation.py | diff -u orientation.log -`. The [checker](orientation.py) uses exact arithmetic over $F_{64}$ with $t^6+t+1=0$. For $d=16$, it takes 17 anchor indices on each side, eliminates the line coefficients by interpolation and reduces the remaining equations on 2,312 coefficients, in each orientation. The [log](orientation.log) gives the ranks. For a smaller seven-label restriction it also builds the raw matrices and compares both methods. The tower argument was independently reviewed as a written proof. No new Lean build was run.

[top]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/consequences.tex#L5-L11
[matrix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L25-L35
[map]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L19-L34
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L18
[chains]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L93-L102
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Nullity/Monotone.lean#L56-L77
[many]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L59-L68
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L135-L142
[third]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L65-L83
[complex]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Betti.lean#L9-L42
[terms]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Betti/Systems.lean#L68-L103
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Betti/Homology.lean#L161-L179
[betti]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L38-L49
[cover]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Sanity/Covers.lean#L47-L63
[weights]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Graphs.lean#L64-L74
[weighted]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Graphs/Weighted.lean#L86-L94
[residual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L30-L43
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L22-L31
[extract]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L104-L115
[cofinal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Nullity/Monotone.lean#L83-L86
