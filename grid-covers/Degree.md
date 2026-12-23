# Note 195 · One less degree gives four independent fibers at every level

Fix **any** [setting of the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L23). Thus $h$ is a power of a prime $p$, $h>2p$, $q=h^2$, $d=2h$, and the field is $\mathbb F_q$. At every $m\ge2$ the following hold.

* Any values on all the points above one base point extend to a function of degree at most **$d-1$** on every lifted row and column of $G/N_m$.
* With the original degree bound $d$, arbitrary values above any two-by-two base rectangle extend simultaneously. Consequently $\nu(N_m)\ge4$ and the original congruence-chain limit $L$ is at least **four**.

The [formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L109-L123) gives degree $d$ on a single fiber and the lower bound one. The sharper degree also makes it possible to [calculate the other limits in terms of this one](Exact.md). This is a written strengthening. It does not identify a flaw in the existing proof.

## 1. Use the translated factorization before taking the root

For fixed $m$, represent the elements of $G/N_m$ by their matrices over $\mathbb F_q[z]/(z^m)$ acting on a vector space of dimension $2m$ over the field. The steps have matrices $I+t^h E_1$ and $I+t E_2$, with $E_1^2=E_2^2=0$. Any prescribed function on the fiber $H/N_m$ extends by finite-field interpolation to a polynomial $\varphi$ of total degree at most some $D$ in the matrix entries. See [the formal representation and extension](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions.lean#L50-L74).

Set $k=4hD+1$ and $P=q^k$. Use the [paper's construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L104-L116) with the [finite product](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L69-L118)
$$
W_k=B_{k-1}\cdots B_0,\qquad
B_i=u_1(x^{q^i}-x^{q^{i+1}})u_2(y^{q^i}-y^{q^{i+1}}).
$$
At position $(a,b)$ of $g$ truncate $\varphi(gW_k)$ modulo $x^P,y^P$ and then substitute $(-a,-b)$. At the origin this gives the prescribed function since $W_k(0,0)=I$.

For the selected line direction use along-line variable $X$, transverse variable $Y$, and the following parameters.

| Direction | $X,Y$ | $E,F$ | $e,f$ | $s$ |
|---|---|---|---|---|
| Row | $x,y$ | $E_1,E_2$ | $h,1$ | $0$ |
| Column | $y,x$ | $E_2,E_1$ | $1,h$ | $1$ |

In both cases $2e q^s=df$. Write $u(T)=I+T^e E$ and $v(T)=I+T^f F$. Telescoping in the selected direction gives
$$
W_k=u(-X^P)V_k,\qquad
V_k=C_{k-1}\cdots C_0 u(X),\qquad
C_i=u(X^{q^{i+s}})\,v(Y^{q^i}-Y^{q^{i+1}})\,u(-X^{q^{i+s}}).
$$
Thus $V_k$ can replace $W_k$ modulo $X^P$ at each fixed group element. It satisfies [the exact translation identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L120-L133)
$V_k(X+t,Y)=u(t)V_k(X,Y)$ for $t\in\mathbb F_q$. The order is important. One first makes the replacement at the actual element $g\,u(t)$ and then translates $V_k$. Translating a congruence modulo $X^P$ would be invalid.

## 2. A digit bound rules out the top degree

**Claim.** For every constant $g$, the polynomial $\varphi(gV_k)$ has no monomial $X^aY^b$ with $b<P$ and $a\ge dP$.

Put $A=X^{e q^{i+s}}$. The entire $i$-th conjugate is
$$
C_i=I+(Y^{f q^i}-Y^{f q^{i+1}})
          \bigl(F+A(EF-FE)-A^2 EFE\bigr).
$$
This is the expansion behind the [formal weight estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L144-L165). For each term of exponents $a,b$ call $db-a$ its deficit. Additivity of exponents makes these deficits additive in a product. Apart from the identity, just one possible term has deficit zero, namely the term with $Y^{f q^i} A^2$ and matrix coefficient $-EFE$. Every other nonidentity term has deficit at least $e$ since $df=2e q^s$. Terms with zero matrix coefficient can be discarded.

Expand a monomial of $\varphi$ using at most $D$ entries of $gV_k$. For each entry select one **matrix term** in each factor and take the entry of the resulting matrix product. Keep only nonzero contributions. The final $u(X)$ in each entry can lower the deficit by at most $e$. Thus a contribution with $b<P$ and $a\ge dP$, of negative total deficit, could use at most $D$ positive-deficit terms across all conjugates.

In one such product, delete the identity factors. Two consecutive zero-deficit conjugate terms would annihilate the product since $(EFE)^2=0$. If that product contains $r$ positive-deficit conjugate terms it therefore has at most $r+1$ zero-deficit conjugate terms. Across at most $D$ products there are at most $3D$ nonidentity conjugate terms in all. This uses the matrix product inside each entry before multiplying those entries as scalars.

Each such term contributes $f q^i$ or $f q^{i+1}$ to $b$. Its base-$q$ digit sum is $f\le h$. Carries never increase digit sum. Thus $s_q(b)\le3hD$. On the other hand $db-a\ge-eD$ by the same factor expansion, so $b\ge P-hD$. Subtracting from $P-1$ complements the $k$ base-$q$ digits. Hence
$$
s_q(b)=k(q-1)-s_q(P-1-b)\ \ge\ k(q-1)-hD\ >\ 3hD .
$$
This contradiction proves the claim. Cancellations between contributions can only remove monomials.

**An alternative bound using the particular congruence matrices.** If $k$ is allowed to depend on $m$, take $k=2hmD+1$ instead. Each nonidentity conjugate term has a matrix coefficient divisible by $z$ over $\mathbb F_q[z]/(z^m)$, since it contains $F$. A product containing $m$ such terms vanishes before the representation as a $2m$ by $2m$ matrix over the field. Thus at most $(m-1)D$ such terms contribute to $b$, giving $s_q(b)\le h(m-1)D$. The coarse estimate $db-a\ge-eD$ and the same complement argument give $s_q(b)\ge k(q-1)-hD$, again impossible. This route does not require distinguishing the zero-deficit terms.

## 3. Pass to the actual matrix

Take $g$ on the line at along-line coordinate zero. Truncate $\varphi(gV_k)$ modulo $Y^P$ and substitute the negative of the transverse coordinate. By the claim the resulting polynomial $\psi(X)$ has degree **strictly less than $dP$**. At $g\,u(t)$ the remaining operation is to truncate $\psi(X+t)$ modulo $X^P$ and set $X=-t$. Since $(X+t)^P=X^P+t$, a monomial of exponent $jP+r$ with $0\le r<P$ contributes $t^j$ if $r=0$ and zero otherwise. This is [the source's root calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Root.lean#L50-L71), now with $j\le d-1$. The same $W_k$ works in both directions. This proves the first assertion over the origin. Left translation by any group element preserves the line parameters and carries this full fiber to another, so the assertion holds over every point.

Choose two distinct values in each coordinate. At each of the resulting four points extend the desired data on its full fiber in degree $d-1$. Multiply that extension by the two degree-one Lagrange factors in the respective base coordinates, one on its designated coordinate and zero on the other. Summing the four functions gives a solution of degree at most $d$ with all data prescribed. These fibers have $[H:N_m]$ points each. The [matrix normalization](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L19-L35) therefore gives $\nu(N_m)\ge4$. This strengthens the lower estimate for the original matrix. Transporting the matrix by prime-field coordinates multiplies nullities by $[\mathbb F_q:\mathbb F_p]$ as in [the source](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L118-L125).

## Checks

Run **python3 -B degree.py** and compare [degree.log](degree.log). [The check](degree.py) tests deficits in both orientations, enumerates short products with the square-zero restriction and checks the digit bounds at finite parameters. The all-level conclusion above is a written proof. No Lean replay of this strengthening is claimed.
