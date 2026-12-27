# Note 195 · The full row degree from a polynomial that vanishes everywhere

**At the valid cutoff $P=q^2$, a polynomial that is zero on every matrix over the finite field can produce any prescribed row polynomial of degree at most $2h$ with zero constant term.** This holds on any one chosen row at height $b\ne0$, at every level $m\ge4$, in every [setting of the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L23). On a row at height zero the output is forced to be zero. The statement concerns one row at a time.

For example, over 64 elements the output can be $t^{16}$, even though the input polynomial vanishes at every finite matrix. This sharpens [finding 107](../../v1-audit/195/Bridges.md). The earlier degree-fifteen bound uses a [larger cutoff](../../grid-covers/Degree.md#2-a-digit-bound-rules-out-the-top-degree). The degree-sixteen bound at this valid cutoff is sharp. [Theorem 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L45-L80) survives because the [dimension proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions.lean#L76-L85) requires one extension for each prescription. It imposes no uniqueness across interpolating polynomials.

## Computing the row

Write $q=h^2$, $A=[z]g_{12}$ and $U=[z^3]g_{12}$. Both coordinates are linear in the entries of the [matrix representation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L67-L71). For $1\le j\le 2h$, choose $H,s$ with $jh=2H+s$, $s\in\{1,2\}$, and use

$$
\varphi=(A^{sq}-A^s)U^H.
$$

Here $0\le H\le q-1$ and $h\deg\varphi\le h(3q-1)<P$. We have $A^q=A$ at every finite matrix. The polynomial itself still matters inside the [extension rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L104-L115).

Start the row at $g=u_2(b)$, and write $X_i=X^{h q^i}$. Use the [telescoped series](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L82-L95) before translating. Modulo $Y^P$ the updated coordinates are

$$
A'=X_0,\qquad U'=(X_1 X_0-X_1^2)Y^q.
$$

Indeed the first row of $g$ is $(1,0)$. A contribution to the upper right entry of order three uses exactly one lower step between two upper steps. For each conjugate the contribution is $(X_iX_0-X_i^2)(Y^{q^i}-Y^{q^{i+1}})$. The term with $i=0$ cancels. Only $i=1$ remains. No power of $Y$ in the resulting polynomial reaches $P$, since $qH<P$.

Put $Y=-b$. The highest $X$ power comes from $X_0^{sq}(-X_1^2)^H$, with exponent $hq(s+2H)=jP$ and coefficient $b^H$. Every other exponent is $jP-h(q-1)r$ for some $1\le r\le q+1$. Indeed choosing the mixed term $i$ times loses $h(q-1)i$, and using $A^s$ instead loses another $h(q-1)s$. Divisibility by $P$ would force $h^3\mid r$, impossible. Thus [extracting multiples of $P$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Root.lean#L54-L71) gives precisely $b^Ht^j$.

For $b\ne0$ divide by $b^H$ and take linear combinations. To handle a row with starting matrix $g_0$ at $(0,b)$, precompose the polynomial with left multiplication by $u_2(b)g_0^{-1}$. This preserves positions and the degree bound. Conversely, at $t=0$ the transverse substitution leaves only the value of the polynomial on $g_0 u_2(-b)$, since the transverse degree there is at most $D<P$ for $D=\deg\varphi$. At $b=0$ the along-row polynomial before extraction has degree at most $hD<P$, so only its constant survives. These two arguments apply to every input vanishing on the finite matrices with $hD<P$.

## Reproduction and scope

Run `sh replay.sh` with Lean 4.34.1, Std and Python 3.10 or later. [Sharp.lean](Sharp.lean) proves the parameter choice, cutoff and divisibility test for every admissible size. The [runner](replay.sh) compares [four axiom reports](expected.log) and [two complete sets of row tests](direct.log). [The independent computation](direct.py) multiplies the [original finite factors](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L69-L72) at the moving point and truncates both variables, for all 16 and 18 positive degrees at heights zero and one over the fields of 64 and 81 elements. It uses only prime-subfield coefficients. The general matrix expansion, translation and application to the theorem are written arguments.
