# Note 195 · Does the finite product give the regular function in Section 2?

**Yes, for the same interpolating polynomial and the same cutoff.** The [authors explicitly leave this identification outside Lean][scope]. We checked it directly. In fact, all $P^2$ coefficients in the [geometric decomposition][split] obey the required degree bound on whole algebraic lines. Only the coefficient at $(0,0)$ is needed for [Proposition 5.1][prop]. This gives another proof of the extension step without translating an infinite product.

## Why order and truncation matter

Use the [actual parameters][settings] $q=h^2$, $d=2h$, $F=\mathbb F_q$. Superscript $(P)$ raises individual matrix entries to $P=q^k$. Put $B=u_1(x-x^q)u_2(y-y^q)$, $B_i=B^{(q^i)}$ and $W_k=B_{k-1}\cdots B_0$ as in [Lean][product]. Then $W_k^{(q)}B=W_{k+1}$. Every later factor equals the identity modulo $(x^P,y^P)$, so the [paper's infinite product][infinite] and $W_k$ give exactly the same rectangular truncation, even after polynomial substitution in the entries.

The descending order is essential. At $k=2$ and any level $m\ge3$, the coefficient of $z^2x^h y^q$ in the upper-left entry of $B_1B_0$ is $-1$. It comes from the upper and lower steps inside $B_0$. In $B_0B_1$ the upper step of $B_0$ also pairs with the lower one of $B_1$, cancelling that coefficient. Both exponents survive truncation. The source uses the correct order.

## An explicit splitting

Take a matrix $T$ of independent variables. For a polynomial $\varphi$ over $F$ in the matrix entries, group powers of $x,y$ by residues modulo $P$ to write

$$
\varphi(T^{(P)}W_k(x,y))
=\sum_{0\le i,j<P}x^iy^j Q_{ij}(T,x,y)^P .
$$

This is an ordinary polynomial identity. Every exponent of an entry of $T$ is already a multiple of $P$, and every scalar is fixed by the $P$-power map. On the [Lang surface][surface], iterating $w=w^{(q)}B$ gives $w=w^{(P)}W_k$. Substitution $T=w$ therefore gives the claimed decomposition. The same grouping works with additional $x,y$ factors in the input. Inverting the determinant adds no obstruction since $\det B=1$ and $(\det w)^{q-1}=1$ on this surface.

To check uniqueness, take any geometric point $(g,a,b)$ over the algebraic closure. In the ring with $X^P=Y^P=0$ put $x=a+X$, $y=b+Y$ and $w=g^{(P)}W_k(x,y)$. Its constant matrix is $g$, so it is invertible. The equation holds since $B_k(x,y)=B_k(a,b)$ in this ring and $g^{(Pq)}B_k(a,b)=g^{(P)}$. Every regular function raised to $P$ now equals its constant value raised to $P$. The products $(a+X)^i(b+Y)^j$ for $i,j<P$ form a basis by triangularity. A decomposition of zero thus forces all its coefficients to vanish at every geometric point. The surface is reduced after base change to the algebraic closure, by étaleness over the plane. The coefficients therefore vanish as regular functions.

If $g,a,b$ are defined over $F$, every $B_i$ is unchanged by the two shifts. Consequently

$$
\varphi(gW_k(X,Y))\equiv
\sum_{i,j<P}(a+X)^i(b+Y)^j Q_{ij}(g,a,b)
\pmod{(X^P,Y^P)}.
$$

Take the unique representative with both degrees below $P$, **then** substitute $(-a,-b)$. The answer is $Q_{00}(g,a,b)$, precisely [Lean's root][root]. Substitution before reduction would in general be invalid. This comparison fixes $\varphi$ and $P$. It does not identify the outputs for [different interpolants or different cutoffs](Bridges.md).

## Degree on the entire line

Assume $\deg\varphi\le D$ and $P>Dh$. In the polynomial identity take $T=g u_1(x)$ and $y=b+Y$ with $g,b$ defined over $F$. The left side becomes

$$
\varphi(g u_1(x^P) W_k(x,Y)).
$$

By [finite telescoping][telescope] the corrected matrix $u_1(x^P)W_k$ has [weights][weights] $r\le h+d s$ on every monomial $x^r Y^s$. Modulo $Y^P$ the left side has $x$-degree at most $Dh+d(P-1)<(d+1)P$. The right side becomes

$$
\sum_{j<P}(b+Y)^j\sum_{i<P}x^i Q_{ij}(g u_1(x),x,b)^P.
$$

Changing the transverse basis from $Y^j$ to $(b+Y)^j$ uses only scalars. Within each coefficient, different $i$ occupy disjoint exponent classes modulo $P$. Thus every restricted $Q_{ij}$ has degree at most $d$ in $x$. For columns take $T=g u_2(y)$ and $x=a+X$. The corrected matrix is $u_2(y^P)W_k(X,y)$, now with $y$-degree bounded by $1+d s$ at $X$-order $s$. The same reasoning uses $D+d(P-1)<(d+1)P$. Both estimates are polynomial bounds before evaluation at field elements. Neither requires a single polynomial satisfying both shift laws, the obstruction in [finding 62](../../findings-62-65/Shift.md).

At the origin $Q_{00}(g,0,0)=\varphi(g)$. Interpolating prescribed values on the matrices above the origin now gives [one independent solution per sheet][lift]. This supplies the [large limit and the positive lower bound for the fixed intersections][limits]. Theorem 1.2 survives.

## Independent checks

Run `python3 -I -B series_check.py | diff -u series_check.log -`. The [calculation](series_check.py) uses the actual matrices modulo $z^6$ at $q=64,81$ and $k=1,2$. It compares all restricted residue coefficients from two expansions, checks the entrywise Frobenius identity and the reversed product, and tests the root at each prime-subfield parameter. See the [log](series_check.log). The samples use selected monomials and prime-subfield line data. The all-level argument above is handwritten.

[scope]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/README.md#L57-L60
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/idea.tex#L43-L55
[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L60-L65
[settings]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L11
[product]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L69-L79
[infinite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L67-L80
[surface]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L180-L195
[root]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Root.lean#L21-L30
[telescope]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L106-L118
[weights]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L144-L165
[lift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions.lean#L50-L85
[limits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L44-L71
