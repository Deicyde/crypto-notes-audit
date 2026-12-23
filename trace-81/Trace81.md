# Note 195 · The field of 81 elements completes the exact trace-chain calculation

For **every** [setting of Note 195](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L23) and every $m\ge2,\ j\ge0$,
$$
\boxed{\quad[H:N_m\cap K_j]=[H:N_m]\,t_j,\qquad
\nu(N_m\cap K_j)=\nu(N_m)/t_j,\qquad t_j=[H:H\cap K_j].\quad}
$$
In fact every solution at $N_m\cap K_j$ is pulled back from $N_m$. In particular, if $L=\lim_m\nu(N_m)$, the [paper's fixed-$j$ limits](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L114-L123) are exactly $L/t_j$, and $t_m\nu(N_m\cap K_m)\to L$.

The [earlier calculation](https://github.com/Deicyde/crypto-notes-audit/blob/99c419058fef5b22b5406e0121bbfbfd27107989/grid-covers/Exact.md) proves this except at $p=3,h=9$. At this setting the rectangle of crossings with both traces nonzero has 54 labels per side. The earlier interpolation argument covers only 45. Here we prove the remaining case. We will need to rule out only **one** possible discrepancy between row and column polynomials. We do this by constructing a function with prescribed behavior on the two axes.

Throughout the proof let $F=\mathbb F_{81}$, $d=18$ and $A=G/N_m$. Write $x,y$ for the two position coordinates on $A$, and $\tau(x)=x+x^3+x^9+x^{27}$ for the trace. A solution on $A$ has degree at most 18 on each line. The [line parameters and normalization](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L19-L35) are those of the paper.

## 1. Reduction to one scalar discrepancy

For $j=0,1$ the trace quotient is trivial. Let $j\ge2$ and let $D=G/K_j$ be the [trace image](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Construction.lean#L72-L95) modulo $z^j$. Its position map has range $\mathbb F_3^2$ and sends its two generators $U=u_1(1)$ and $V=u_2(1)$ to the standard basis vectors. Write $B$ for its kernel. Then $B$ is the image of $H$. Indeed any word at position $(x,y)$ with both traces zero can be multiplied by $u_1(-x)u_2(-y)$ to reach position zero without changing its trace image. Thus $|B|=t_j$.

Use the **entire** finite group
$$
E=\{(a,\xi)\in A\times D:\operatorname{pos}(\xi)=(\tau(x(a)),\tau(y(a)))\}.
$$
It is a 3-group by [the congruence construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L7-L17). Both projections are onto by surjectivity of position and trace. Identify $B$ with the kernel of $E\to A$. We do not yet assume the diagonal image of $G$ in $E$ is all of $E$.

On $E$ impose the line conditions by right multiplication by the pairs
$$
(u_1(t),U^{\tau(t)}),\qquad (u_2(t),V^{\tau(t)}),\qquad t\in F.
$$
Denote the resulting space by $S_E$. Left translations preserve it. The $B$-fixed part is exactly the pullback of $S(A)$, since the fibers of $E\to A$ are the left $B$-orbits.

Suppose this pullback is proper. A nonzero representation of a finite 3-group in characteristic three has a nonzero fixed vector. For instance, on the finite vector space all nontrivial orbit sizes are multiples of three and zero is fixed. Apply this to the quotient by the pullback, choosing a representative $f$ of a nonzero fixed class. Thus for every $k\in E$ the difference $f(ke)-f(e)$ depends only on the projection of $e$ to $A$ and is a solution there.

For $b\in B$ this difference is constant. Indeed each $k=(a,1)$ in $E$ commutes with $b$. The difference $f(ke)-f(e)$ agrees at $be$ and $e$, so $f(be)-f(e)$ agrees at $ke$ and $e$. Its descended function on $A$ therefore depends only on the trace position. On each line it is constant on a set of 27 parameters and has degree at most 18, so it is constant on the entire line. The steps generate $A$, proving the assertion.

Write the constant as $\chi(b)$. This defines a nonzero additive homomorphism $B\to F$ because $f$ does not descend. It is invariant under conjugation by $E$, since $f(ke)-f(e)$ agrees at $be$ and $e$. Hence it is invariant under conjugation by $D$. The group $B$ is the normal closure of $[U,V]=UVU^{-1}V^{-1}$ in $D$, since commuting the generators gives a group of order at most nine, and the position quotient already has order nine. Modulo $\ker\chi$ the image of $B$ is central. The commutator identity in this quotient gives
$$
\chi([U^r,V^s])=rs\,\chi([U,V]),\qquad \chi([U,V])\ne0 .
$$

At $a\in A$ of position $(x,y)$ read $f$ at the two points
$$
(a,V^{\tau(y)}U^{\tau(x)}),\qquad (a,U^{\tau(x)}V^{\tau(y)}).
$$
The first gives a polynomial of degree at most 18 on each row, and the second on each column, by the right steps. The second point is the first multiplied on the left by the corresponding commutator in $B$. Dividing the two functions by $\chi([U,V])$ therefore gives row and column functions $R,C$ on $A$ satisfying
$$
C-R=\tau(x)\tau(y).
\tag{1}
$$
We will show that (1) is impossible.

## 2. Choosing the interpolant and the two directions

Use [the paper's matrix representation and interpolation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L65-L76) on the $2m$-dimensional vector space over $F$. Choose a polynomial $\psi$ in the matrix entries, equal to one at the identity of $A$ and zero at all other points over the origin. **Cube the interpolant.** Put $\varphi=\psi^3$, which keeps the prescribed zero and one values, and choose $P=81^k>9D_0$ where $D_0=\deg\varphi$ is the total degree after cubing. Use formal variables $X,Y$ and the [finite product](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L69-L118)
$$
W=B_{k-1}\cdots B_0,\qquad
B_i=u_1(X^{81^i}-X^{81^{i+1}})\,u_2(Y^{81^i}-Y^{81^{i+1}}).
$$
Write $F_g=\varphi(gW)$ for $g\in A$. Let $f_0(g)$ be its truncation modulo $X^P,Y^P$ evaluated at $(-x(g),-y(g))$. It gives the prescribed data over the origin. Write
$$
R_g=\varphi(g\,u_1(X^P) W),\qquad
C_g=\varphi(g\,u_2(Y^P) W).
$$
Before cubing, the corresponding expressions agree with $\psi(gW)$ modulo $X^{9P}$ and $Y^P$, respectively, since $u_1(t)=I+t^9 E_1$ and $u_2(t)=I+t E_2$. In characteristic three, cubing makes both agreements valid **through** exponent $P$ in the relevant variable.
$$
R_g\equiv F_g\bmod X^{27P},\qquad C_g\equiv F_g\bmod Y^{3P}.
$$
The [directional translation identities](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L120-L133) give
$$
R_{g u_1(t)}(X,Y)=R_g(X+t,Y),\qquad
C_{g u_2(t)}(X,Y)=C_g(X,Y+t).
$$
The [monomial bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L144-L165) give $a\le9D_0+18b$ in $R_g$ and $b\le D_0+18a$ in $C_g$ for exponents $(a,b)$. In each conjugate the degree in the line variable is at most 18 times that in the other variable. The final step contributes at most 9 or 1 extra degrees per matrix entry, and each product in $\varphi$ uses at most $D_0$ entries. By the [root calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L104-L116), $f_0$ has degree at most 18 on each line. We use only this original bound.

## 3. A test function that detects the discrepancy

For a polynomial $P_0$ of degree at most 18, the function $t^{53}P_0(t)^{27}$ on the **nonzero** elements of $F$ extends to a polynomial of degree at most 59 whose constant term is $([t]P_0)^{27}$. Indeed the exponents $53+27i$ for $0\le i\le18$, reduced modulo 80 to the range 0 through 79, are in
$$
\{53,\ldots,59\},\qquad\{0,\ldots,5\},\qquad\{27,\ldots,32\}
$$
according as $i$ is $0,1,2$ modulo three. Only $i=1$ gives zero. This reduction must be used on the punctured line first.

To supply the right values on the missing axes, modify the root at zero. In a single variable $X$ put
$$
\rho_t(H)=
\begin{cases}
\sum_{j<P}[X^j]H\,(-t)^j,&t\ne0,\\
\left[X^P\right]H,&t=0,
\end{cases}
\qquad
M(t)=\begin{cases}t^{53},&t\ne0,\\1,&t=0.\end{cases}
$$
On $A$ define
$$
w(a)=M(x)M(y)\bigl(\rho_x^X\rho_y^Y F_a\bigr)^{27}.
$$
The superscripts indicate the variable. The operations commute because they are linear coefficient extractions in separate variables. Away from the two axes this gives $x^{53}y^{53} f_0(a)^{27}$. We still use the ordinary $f_0$ of Section 2 to calculate the total over each fiber.

To check the line degrees of $w$, take a row at fixed $y$ with representative $g$ at first coordinate zero. At the **fixed** group element $g u_1(t)$ replace $F$ by $R$ before translating. This is valid even for $t=0$ by the strengthened congruence. Put $H(X)=\rho_y^Y R_g$. The transverse operation selects only exponents of $Y$ at most $P$, so $\deg H\le9D_0+18P<19P$. The expression inside the 27th power becomes
$$
\rho_t^X\bigl(H(X+t)\bigr).
$$
For $t\ne0$ this equals $P_0(t)=\sum_{j=0}^{18}[X^{jP}]H\,t^j$ by [the root calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Root.lean#L50-L71). Indeed $(X+t)^P=X^P+t$, so a monomial of degree $jP+r$, $0\le r<P$, contributes $t^j$ if $r=0$ and zero otherwise. For $t=0$ the modified operation gives exactly $[X^P]H=[t]P_0$. The punctured-line calculation now shows that the entire row of $w$ has degree at most 59, with the correct value at zero. For a column replace $F$ by $C$ at $g u_2(t)$ and use $H(Y)=\rho_x^X C_g$, of degree at most $D_0+18P<19P$. The same argument works, including at the origin because both operations there select their $P$-th coefficient.

Consequently $\sum_{a\in A} w(a)(C(a)-R(a))=0$ for any functions of the specified column and row degrees. Sum separately over columns and over rows. Each summand on a line has degree at most $59+18=77<80$, so its sum over the field vanishes, also for the constant term.

On the other hand, let $T(x,y)$ be the sum of $f_0$ on the full fiber over $(x,y)$. It has degree at most 18 in each variable, by summing the row polynomials for fixed $y$ and the column polynomials for fixed $x$, then using uniqueness of grid interpolation. Its constant term is $T(0,0)=1$. Since the traces vanish on the axes,
$$
\sum_{a\in A} w(a)\tau(x(a))\tau(y(a))
=\sum_{x,y\ne0}x^{53}y^{53}\tau(x)\tau(y)T(x,y)^{27}=1.
$$
Indeed in each variable the exponents $53+27i+u$, $0\le i\le18$ and $u\in\{1,3,9,27\}$, are divisible by 80 only when $i=0,u=27$. Each such one-variable sum gives $80=-1$ in $F$. Thus exactly the constant coefficient of $T$ contributes, with factor $(-1)^2$. This contradicts (1).

## 4. Returning to the actual chain

We have proved $S_E=S(A)$ by pullback. The diagonal image of $G$ in $E$ projects onto $A$. Its indicator is constant on all right lines and so belongs to $S_E$. Since that indicator descends and its support projects onto $A$, it is identically one. Thus the image is all of $E$. Its kernel is exactly $N_m\cap K_j$, and $|E|=|A|t_j$. This proves the two boxed identities for the remaining setting. The argument does not evaluate $L$ and does not change the formal theorem.

## Checks

Run **python3 -B trace81.py** and compare [trace81.log](trace81.log). The [finite checks](trace81.py) use the field $\mathbb F_3[z]/(z^4+z+2)$, test all nine commutators at $j=3$, and check the root at $m=3$ as follows.

Use the [surface coordinates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Surface.lean#L65-L107) $(x,y,h_0)$, where $h_0$ is the upper-left degree-two coefficient. Take $\psi=1-h_0^{80}$, $\varphi=1-h_0^{240}$ and $P=81^2$. Here $P>9\cdot240$. Sparse polynomial multiplication, keeping both exponents through $P$, gives the ordinary root
$$
f_0=1-h_0^8(h_0-x^9y)^{72}.
$$
Before taking the 27th power and multiplying by the $M$ factors, the modified root on $x=0\ne y$ is $-h_0^{71}y^9$, on $y=0\ne x$ it is $h_0^{79}x^9$, and at $x=y=0$ it is zero. The script uses those formulas on all 531,441 points. It checks 21 vanishing moments, against powers 0 through 20, on each of the 13,122 lines. They force all coefficients of degrees 60 through 80 to vanish by the field power sums. The final trace-product pairing is one.

The all-level proof above is written mathematics. It does not claim a Lean formalization of the strengthening.
