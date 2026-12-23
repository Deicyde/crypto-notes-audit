# Note 195 · Exactly when the trace quotient adds a solution

The [81-element argument](Trace81.md) works in **every** [setting of the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L23), using only the original degree estimate in the paper. Combining it with the [sharpness proof](Sharp.md) gives the first degree at which the additional quotient changes the solution space. This depends on the congruence level, and is independent of the trace level once the latter reaches three.

Let $F=\mathbb F_q$ with $q=h^2$, where $h$ is a power of the prime $p$ and $h>2p$. Put
$$
Q=q/p,\qquad \ell=h/p,\qquad d=2h,\qquad b_* = Q-1-2\ell .
$$
Use $S_b(N)$ for the paper's space of functions of degree at most $b$ along each lifted line, and $\nu_b(N)=\dim_F S_b(N)/[H:N]$. Keep $G,H,N_m,K_j$ exactly as defined in [the source](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Construction.lean#L54-L108) and put $t_j=[H:H\cap K_j]$.

**Result.** For every $m\ge2,\ j\ge0$,
$$
[H:N_m\cap K_j]=[H:N_m]\,t_j.
$$
For $j\le2$ we have $N_m\cap K_j=N_m$. For $j\ge3$ put
$$
b_{\mathrm{new}}(m)=
\begin{cases}
Q,&m=2,\\
Q-\ell,&m=3,\\
Q-2\ell,&m\ge4 .
\end{cases}
$$
For these $j\ge3$ and every integer $b\ge0$ the pullback $S_b(N_m)\to S_b(N_m\cap K_j)$ is an isomorphism **if and only if** $b<b_{\mathrm{new}}(m)$. Equivalently, for $j\ge3$,
$$
\nu_b(N_m\cap K_j)
\begin{cases}
=\nu_b(N_m)/t_j,&b<b_{\mathrm{new}}(m),\\
>\nu_b(N_m)/t_j,&b\ge b_{\mathrm{new}}(m).
\end{cases}
$$
Here we prove the index formula and the equality range. [Sharp.md](Sharp.md) proves strictness by explicit solutions.

The original degree $d$ is in the equality range at every level. Indeed $h/p$ is a power of $p$ greater than two. For $p=2$ we have $Q\ge4h$, and for $p\ge3$ we have $Q\ge3h$. In both cases $Q-2h-2h/p\ge1$, so $d\le b_*$. At $p=2,h=8$ the first extra solution occurs at degrees $32,28,24$ for $m=2,3,\ge4$ respectively. At $p=3,h=9$ it occurs at $27,24,21$.

**Which matrix?** Only $b=d$ uses the original matrix. For $0\le b<q$ replacing $d$ by $b$ in the [matrix and its proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L25-L35) gives a $q^2\times2q(b+1)$ matrix with powers $0,\ldots,b$. Values on a line still determine its coefficients. For $b\ge q$ the statement concerns functions only, since evaluation then has a kernel. As spaces of functions, the spaces already stabilize at $b=q-1$ by interpolation.

## 1. The group reduction

Write $\tau(t)=\sum_{a=0}^{\log_p q-1}t^{p^a}$ for the field trace. It is linear over $\mathbb F_p$ and onto, since the displayed polynomial is nonzero of degree $Q<q$ and takes values in $\mathbb F_p$. All fibers have size $Q$.

Assume $j\ge2$. Write $A=G/N_m$, $D=G/K_j$ and identify $D$ with the image after [applying the trace to each step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L47-L56) and reducing modulo $z^j$. Use the reductions of $U=u_1(1),V=u_2(1)$ in the **target** as generators of $D$. Equivalently, these are the source classes $u_1(s)K_j,u_2(s)K_j$ for any $s$ with $\tau(s)=1$. The source label $1$ can have trace zero, as it does in characteristic two here. Both generators have order $p$. Since reduction modulo $z^2$ keeps position, $D$ maps onto $\mathbb F_p^2$ with $U,V$ going to the standard basis. The kernel $B$ is the image of $H$ and has order $t_j$. In fact any word in $G$ mapping into $B$ has position $(x,y)$ with both traces zero. Multiplication by $u_1(-x)u_2(-y)$ puts it in $H$ without changing the image.

Take the full group
$$
E=\{(a,\xi)\in A\times D:\operatorname{pos}(\xi)=(\tau(x(a)),\tau(y(a)))\}.
$$
Both projections are onto. This is a finite $p$-group since both factors are [congruence images or subgroups of them](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L7-L17). Its kernel over $A$ is $\{1\}\times B$, also written $B$. Use right steps $(u_1(t),U^{\tau(t)})$ and $(u_2(t),V^{\tau(t)})$ on $E$ to define the line conditions. We denote the corresponding spaces on $E$ and $A$ by $S_b(E)$ and $S_b(A)$. No generation assumption is needed at this point.

Suppose the degree-$b$ solutions on $E$ strictly contain those pulled back from $A$, for some $b<Q$. The pullbacks are exactly the $B$-fixed solutions. The quotient by them has a nonzero class fixed by all left translations of $E$, since every nontrivial orbit of this finite $p$-group on the finite vector space has size divisible by $p$. For a representative $f$ of this class, each difference $f(ke)-f(e)$ descends to a solution on $A$.

For $c\in B$ the difference $f(ce)-f(e)$ is unchanged on replacing $e$ by $ke$ for $k=(a,1)\in E$. Indeed $k$ commutes with $c$ and the difference for $k$ descends to $A$. Thus the solution on $A$ obtained from $c$ depends only on trace position. Each line polynomial is constant on a set of $Q>b$ points and hence constant everywhere. The lines connect $A$, so $f(ce)-f(e)$ is a constant $\chi(c)$.

This gives a nonzero additive homomorphism $\chi:B\to F$, invariant under conjugation by $D$. To see invariance, $f(ke)-f(e)$ takes the same value at $e$ and $ce$ for every $k\in E$, and $E\to D$ is onto. The commutator $[U,V]=UVU^{-1}V^{-1}$ normally generates $B$, since commuting the generators gives a quotient of size at most $p^2$ and the position quotient has that size. Modulo $\ker\chi$ the commutator is central, so
$$
\chi([U^r,V^s])=rs\,\chi([U,V]),\qquad\chi([U,V])\ne0.
$$
Evaluate $f$ at $(a,V^{\tau(y)}U^{\tau(x)})$ and $(a,U^{\tau(x)}V^{\tau(y)})$, respectively. These are row and column functions of degrees at most $b$ in the relevant direction. Their difference is determined by the commutator. Dividing by $\chi([U,V])$ we obtain a row function $R$ and a column function $C$ on $A$ with
$$
C-R=\tau(x)\tau(y).
\tag{1}
$$

## 2. A test function for all primes

We construct $w$ on $A$ of line degree at most
$$
e=q-1-Q+d/p
$$
such that $\sum_{a\in A}w(a)\tau(x(a))\tau(y(a))=1$. Then $b+e\le q-2$ whenever $b\le b_*$. The field sum of every polynomial of degree at most $q-2$ vanishes, including constants. Thus the sums against $R$ and $C$ vanish separately, by rows and by columns. This contradicts (1).

**The exponents.** Put $r=q-1-Q$. For a polynomial $P_0(t)$ of degree at most $d$, the function $t^r P_0(t)^Q$ on nonzero $t$ extends to a polynomial of degree at most $e$ with constant coefficient $([t]P_0)^Q$. Indeed $Q$ is a power of $p$. For $i=pL+c$, $0\le c<p$ and $0\le i\le d$, the residue of $r+Qi$ in $\{0,\ldots,q-2\}$ is
$$
\begin{cases}
r+L,&c=0,\\
(c-1)Q+L,&1\le c<p .
\end{cases}
$$
This follows from $pQ=q\equiv1\bmod(q-1)$. Since $L\le d/p<Q$ the displayed numbers are already in range. The largest is $e$, and only $i=1$ gives zero. For $0\le i\le n\le d$ the maximum is $r+\lfloor n/p\rfloor$, attained at the largest multiple of $p$ up to $n$.

**The two roots.** Use the [paper's representation by matrices of size $2m$ and polynomial interpolation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L65-L76) to choose $\psi$ equal to one at the identity and zero elsewhere over the origin. Take $\varphi=\psi^p$, $D_0=\deg\varphi$, and $P=q^k>hD_0$ with $k\ge1$. Use the [finite product and its two factorizations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L69-L133)
$$
W=B_{k-1}\cdots B_0,\qquad
B_i=u_1(X^{q^i}-X^{q^{i+1}})\,u_2(Y^{q^i}-Y^{q^{i+1}}).
$$
Write $F_g=\varphi(gW)$ and use
$$
R_g=\varphi(g\,u_1(X^P)W),\qquad C_g=\varphi(g\,u_2(Y^P)W).
$$
The replacements for the two line directions satisfy
$$
\begin{aligned}
R_g&\equiv F_g\bmod X^{phP}, & R_{g u_1(t)}(X,Y)&=R_g(X+t,Y),\\
C_g&\equiv F_g\bmod Y^{pP}, & C_{g u_2(t)}(X,Y)&=C_g(X,Y+t).
\end{aligned}
$$
The strengthened congruences follow by raising the congruences for $\psi$ to the $p$-th power. The [monomial bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L144-L165) for exponents $(a,c)$ give $a\le h D_0+dc$ in $R_g$ and $c\le D_0+da$ in $C_g$.

Let $f_0(g)$ be the [ordinary root](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L104-L116), obtained by reducing $F_g$ modulo $X^P,Y^P$ and substituting $(-x(g),-y(g))$. It has the prescribed origin values and line degrees at most $d$. Define a different linear operation in one variable by
$$
\rho_t(H)=
\begin{cases}
\sum_{j<P}[X^j]H\,(-t)^j,&t\ne0,\\
\left[X^P\right]H,&t=0.
\end{cases}
$$
With $M(t)=t^r$ for $t\ne0$ and $M(0)=1$ set
$$
w(g)=M(x)M(y)\bigl(\rho_x^X\rho_y^Y F_g\bigr)^Q .
$$
The two operations commute. Each sees only powers through $P$, so the displayed congruences allow the corresponding replacement at the fixed group element **before** any translation. For a row through $g$ with $x(g)=0$, the polynomial $H(X)=\rho_y^Y R_g$ has degree below $(d+1)P$ by the monomial bound. The expression before taking the $Q$-th power at $g u_1(t)$ is $\rho_t^X\bigl(H(X+t)\bigr)$. At nonzero $t$ this gives
$$
P_0(t)=\sum_{j=0}^d [X^{jP}]H\,t^j
$$
by the [ordinary root calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Root.lean#L50-L71), since $(X+t)^P=X^P+t$. At zero it gives $[X^P]H=[t]P_0$. Therefore the exponent calculation gives degree at most $e$ on the full row. For a column use $\rho_x^X C_g$ and the other monomial bound. This includes the common origin because both coefficients of order $P$ can be read there.

**The pairing.** Sum $f_0$ on each position fiber to obtain $T(x,y)$. For fixed $y$ this sums one polynomial from each row above that $y$, and likewise for columns at fixed $x$. By uniqueness of grid interpolation it has degree at most $d$ in each variable, and $T(0,0)=1$. The trace vanishes on the axes, so
$$
\sum_{a\in A}w(a)\tau(x(a))\tau(y(a))
=\sum_{x,y\ne0} x^r y^r \tau(x)\tau(y) T(x,y)^Q .
$$
In either variable a surviving exponent requires $r+Qi+u\equiv0\bmod(q-1)$ for some $0\le i\le d$ and some trace exponent $u\in\{1,p,\ldots,Q\}$. Multiplying by $p$ gives $i\equiv1-pu\bmod(q-1)$. If $u<Q$, the least nonnegative residue is $q-pu\ge q-Q\ge Q>d$. For $u=Q$ only $i=0$ works. Thus only the constant coefficient of $T$ contributes, with multiplier $(q-1)^2=1$ in $F$. This proves the asserted pairing and rules out (1).

## 3. The two lower congruence levels

We can lower the degree of the test function at $m=2,3$. Keep $r=q-1-Q$. In the pairing calculation only three properties of $f_0,w$ were used. The fiber sum of $f_0$ has degree at most $d$ in each variable, that sum is one over the origin, and $w=x^r y^r f_0^Q$ away from the axes.

**Level two.** Here $A=F^2$. Take $f_0=1$ and $w=x^r y^r$ everywhere. The test function has degree at most $r$ on each line, so it rules out (1) for $b\le q-2-r=Q-1$.

**Level three.** Use the [surface coordinates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Surface.lean#L65-L116) $(x,y,t)$, where $t=[z^2]a_{11}$, and set $c=t-x^h y=-[z^2]a_{22}$. A row fixes $(y,t)$, and a column fixes $(x,c)$. Take
$$
f_0=1-t^{h-1}(c^h)^{h-1}.
$$
Its line degrees are at most $h-1$. Indeed $c^h=t^h-xy^h$ is affine in $x$ on rows and $t=c+x^h y$ is affine in $y$ on columns. Above $(0,0)$ it is $1-t^{q-1}$, the required indicator. The coefficient of $x$ on a row and that of $y$ on a column are respectively
$$
A_t(y)=-t^{q-h-1}y^h,\qquad B_c(x)=c^{q-2}x^h,
$$
by expanding the two expressions, since $h-1=-1$ in $F$.

Use $w=x^r y^r f_0^Q$ off the axes. On $x=0$ set $w=y^r A_t(y)^Q$, and on $y=0$ set $w=x^r B_c(x)^Q$. Both prescriptions give zero at the origin on every sheet. On each row with $y\ne0$ and each column with $x\ne0$ the exponent calculation in Section 2 applies to the degree-$(h-1)$ line polynomial of $f_0$. The axis values supply exactly the missing constant terms. On the axis $x=0$ we have $t=c$ constant along each column. Apply the same calculation to $A_t(y)$, of degree at most $h$ and with zero linear coefficient, so the required value at zero is again zero. On $y=0$ use $B_c(x)$ in the same way. Thus every line has degree at most $r+\ell$, and the pairing is one. This rules out (1) for $b\le q-2-r-\ell=Q-1-\ell$.

## 4. Identification of the subgroup

At $j\ge3$ we have proved that every solution on $E$ descends for $0\le b<b_{\mathrm{new}}(m)$. The indicator of the diagonal image of $G$ is constant on each right line and its support projects onto $A$. Since this indicator descends, the image is all of $E$. The kernel of the diagonal map is $N_m\cap K_j$, and $|E|=|A|t_j$. Taking out the common factor $[G:H]=q^2$ proves the index formula. The unchanged dimension proves the equality for normalized nullities. For $j=0,1$ the trace quotient is trivial. For $j=2$ it only records trace position, already fixed by the point of $A$.

This identification of $E$ is independent of $b$, since the indicator argument already works at $b=0$. Thus the [extra solutions](Sharp.md) constructed on $E$ at $b_{\mathrm{new}}(m)$ give actual solutions at $N_m\cap K_j$ whenever $j\ge3$. Their failure to descend persists for every larger cap.

## Verification

Run **python3 -B uniform.py** and compare [uniform.log](uniform.log). [The script](uniform.py) checks the exponents, thresholds and trace moments for eight settings. Over the fields of orders 64 and 81 it also checks all possible pairs of origin heights at $m=j=3$ by composing two rectangular commutators. Then it verifies the level-two test by its two one-variable factors and checks the level-three test on every point and line.

| Field size | Points at level three | Lines | Vanishing moments per line | Exact maximum test degree | Pairing |
|---:|---:|---:|---:|---:|---:|
| 64 | 262,144 | 8,192 | 28 | 35 | 1 |
| 81 | 531,441 | 13,122 | 24 | 56 | 1 |

For a function on a field of order $q$, interpolation gives a unique polynomial of degree at most $q-1$. Its moment against exponent $i$, for $0\le i<q-1$, is the negative of the coefficient at $q-1-i$, by field power sums. The script checks the moments at $0,\ldots,Q-\ell-1$ and exhibits lines with the next moment nonzero. [The separate 81-element test](Trace81.md) also computes the two root operations directly. The general statement is a written proof and does not modify the upstream Lean theorem.
