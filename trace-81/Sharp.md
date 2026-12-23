# Note 195 · The first degree that creates new trace solutions

Keep [the paper's groups and line coordinates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L23) and [its trace quotients](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L47-L56). Vary only the permitted degree on each line. Put
$$
q=h^2,\qquad F=\mathbb F_q,\qquad Q=q/p,\qquad \ell=h/p ,
$$
where $h$ is a power of the prime $p$ and $h>2p$. Write $S_b(N)$ for the functions on $G/N$ of degree at most the nonnegative integer $b$ on every row and column.

**The first degree at which a solution on $G/(N_m\cap K_j)$ need not come from $G/N_m$ is exactly**
$$
\boxed{
b_{\rm new}(m)=
\begin{cases}
Q & m=2,\\
Q-\ell & m=3,\\
Q-2\ell & m\ge4
\end{cases}
\qquad(j\ge3).}
$$
For $j\le2$ there are no new solutions at any degree, since $N_m\subseteq K_j$.

| Field | Paper's degree | First new degree at $m=2$ | At $m=3$ | At $m\ge4$ |
|---|---:|---:|---:|---:|
| $\mathbb F_{64}$ | 16 | 32 | 28 | 24 |
| $\mathbb F_{81}$ | 18 | 27 | 24 | 21 |

At the original degree $2h$, the pullback is always onto since $Q-2\ell-2h=\ell(h-2p-2)>0$. Indeed $h\ge8$ for $p=2$ and $h\ge3p$ otherwise. Changing the degree gives a different system of equations. Even at the first new degree, the number of extra independent solutions is at least $2(b_{\rm new}(m)-Q/p)+1$.

## 1. What a new solution would imply

Write $A=G/N_m$, $D=G/K_j$, and $\tau(x)=x+x^p+\cdots+x^Q$ for the field trace. For $j\ge3$ view $D$ as the image in the congruence group after applying $\tau$ to every step, with target generators $U=u_1(1)$ and $V=u_2(1)$. These are obtained from source steps with trace one. The source parameter need not be one. For $a\in A$ let $x,y$ denote its position. We use the [uniform descent proof](Uniform.md) for the following facts.

* The diagonal map identifies $G/(N_m\cap K_j)$ with the **whole** group of compatible pairs
$$
E=\{(a,\xi)\in A\times D:\operatorname{pos}(\xi)=(\tau(x),\tau(y))\}.
$$
* If $b<Q$ and there is a new solution, then there are functions $R,C$ on $A$ such that
$$
\tau(x)\tau(y)=R+C,\qquad
\deg_{\rm row} R\le b,\qquad
\deg_{\rm col} C\le b .
\tag{1}
$$
We absorbed the minus sign of the row function into $R$. Each function needs a bound in just one direction.
* No new solutions exist for $b<Q-2\ell$. This proves the lower bound at all $m\ge4$.

For the converse to the second fact, take the following coordinate of the trace component, using one-based matrix indices and the variable $z$ of [the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L8-L17).
$$
c'=-[z^2]\xi_{22}.
$$
This is constant on column steps. On a row step of parameter $s$ it changes by $-\tau(y)\tau(s)$, since elements of $\mathbb F_p$ are fixed by the $h$-th power. Thus $c'+\tau(x)\tau(y)$ is constant on rows. Whenever (1) holds, the function
$$
f(a,\xi)=c'+C(a)=\bigl(c'+\tau(x)\tau(y)\bigr)-R(a)
\tag{2}
$$
has the required degree on both types of lines. This direction works also for $b\ge Q$. Multiplying $\xi$ on the left by $[U,V]=UVU^{-1}V^{-1}$ preserves compatibility and adds one to $c'$, because this commutator is $I+z^2\operatorname{diag}(1,-1)$ modulo $z^3$. Therefore $f$ does not descend to $A$.

## 2. Constructing the first new solutions

At $m=2$ take $R=0$ and $C=\tau(x)\tau(y)$. For the other cases first split off the lower trace powers by putting
$$
R_0=(\tau(x)-x^Q)\tau(y),\qquad C_0=x^Q(\tau(y)-y^Q).
$$
The row degree of $R_0$ and the column degree of $C_0$ are at most $Q/p$. This is at most $Q-2\ell$ since $Q=h\ell$ and $h(1-1/p)\ge2$. We need to split just $x^Qy^Q$.

For $m\ge3$ use the [second-order matrix coefficients](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Surface.lean#L65-L83)
$$
t=[z^2]a_{11},\qquad c=-[z^2]a_{22},\qquad t=c+x^h y .
$$
Here $t$ is constant on rows and $c$ on columns. Since $\ell$ is a power of $p$ and $h\ell=Q$,
$$
x^Qy^Q=t^\ell y^{Q-\ell}-c^\ell y^{Q-\ell}.
$$
Adding the first term to $R_0$ and the negative second term to $C_0$ gives (1) at $b=Q-\ell$.

At $m\ge4$ use one further coefficient,
$$
v=[z^3]a_{21},\qquad w=v+cy .
$$
A right row step leaves the first column of the matrix unchanged. Hence $v$ is constant on rows. A right column step of parameter $s$ adds $zs\,a_{22}$ to $a_{21}$, so $v$ changes by $-cs$ while $y$ changes by $s$. Therefore $w$ is constant on columns. Now
$$
\boxed{
x^Qy^Q=t^\ell y^{Q-\ell}+v^\ell y^{Q-2\ell}
              -w^\ell y^{Q-2\ell}.}
$$
Indeed $w^\ell-v^\ell=c^\ell y^\ell$. Add the first two terms to $R_0$ and the last, with its sign, to $C_0$. The two new row terms are constant along each row. The new column term has degree at most $Q-2\ell$ there. This proves the matching upper bound at all $m\ge4$.

## 3. Why the two lower levels cannot cross sooner

When $m=2$, the position identifies $A$ with $F^2$. In the unique representative of individual degrees below $q$, the coefficient of $x^Q y^Q$ in (1) is one on the left. It would be zero on the right if $b<Q$. Indeed a row bound limits the $x$-degree and a column bound limits the $y$-degree.

Now let $m=3$ and suppose $b<Q-\ell$. By [the coordinate bijection](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Surface.lean#L83-L106) both $(x,y,t)$ and $(x,y,c)$ range freely over $F^3$. Rows are parameterized by $x$ at fixed $y,t$, and columns by $y$ at fixed $x,c$. We can therefore write $R$ as a polynomial in $x,y,t$ of individual degrees below $q$ and $x$-degree at most $b$. Likewise $C$ is a polynomial in $x,y,c$ with $y$-degree at most $b$.

Restrict to $x,y\ne0$ and set $u=c/(x^h y)$, so $t=x^h y(u+1)$. The new coordinate $u$ still ranges over **all** of $F$. For each $u$ compare the coefficient of $x^Qy^Q$ in (1), reducing the two exponents modulo $q-1$ on the punctured coordinates. The powers from 0 through $q-2$ are a basis on $F^\times$. We get
$$
1=\sum_{k=0}^{q-1}\alpha_k (u+1)^k+
   \sum_{k=0}^{q-1}\beta_k u^k ,
\tag{3}
$$
with necessary conditions
$$
\alpha_k\ne0\ \Longrightarrow\ hk\bmod(q-1)\in[Q-b,Q],
\qquad
\beta_k\ne0\ \Longrightarrow\ k\in[Q-b,Q].
$$
For the first condition a term $x^a y^e t^k$ has $a+hk\equiv Q$ with $0\le a\le b$. For the second, a term $x^a y^e c^k$ has $e+k\equiv Q$ with $0\le e\le b$. Since $0<Q-b\le Q<q-1$, there is no exceptional exponent at zero residue.

Equation (3) holds as a polynomial identity because its degree is at most $q-1$ and it holds at all $q$ field elements. The second sum has degree at most $Q$. By the leading term of the first sum, $\alpha_k=0$ for $k>Q$ too. For a remaining nonzero $\alpha_k$ write $k=ah+i$ with $0\le i<h$ and $0\le a\le\ell$. Then
$$
hk\bmod(q-1)=ih+a ,
$$
since $h^2=q$ and $ih+a\le q-h+\ell<q-1$. This residue must be greater than $\ell$ and at most $Q=h\ell$. It follows that $1\le i\le\ell$.

Reduce (3) modulo $u^{\ell+1}$. The entire second sum disappears. In the first sum $(1+u)^k=(1+u^h)^a(1+u)^i$ reduces to $(1+u)^i$. We obtain an equality of polynomials of degree at most $\ell$ expressing one as a linear combination of $(1+u)^i$ with $1\le i\le\ell$. Evaluation at $u=-1$ contradicts that equality. This proves the remaining lower bound.

## 4. Counting independent new solutions

Fix $j\ge3$, write $b_0=b_{\rm new}(m)$ and choose $b_0\le b<q$. Put $a_0=0$ for $m=2$ and $a_0=Q/p$ otherwise. The solution in (2) has row degree at most $a_0$ and column degree at most $b_0$. Its difference under left multiplication of the trace component by $[U,V]$ equals one.

A second solution with the two bounds exchanged and the same difference is obtained by swapping the axes and negating the function. Indeed, apply the $h$-th power to the **field coefficients** in both matrices, keeping $z$ fixed, and conjugate by the matrix interchanging the two basis vectors. This interchanges $u_1(s)$ with $u_2(s)$ since $s^{h^2}=s$. It preserves the congruence levels, exchanges $x,y$ and preserves compatibility. It sends $[U,V]$ to its inverse, which accounts for the negation.

Multiply the first function by the monomials $x^a y^e$ with $0\le a\le b-a_0$ and $0\le e\le b-b_0$. For the second use the transposed rectangle, keeping only one function for each monomial in the union. All satisfy both degree constraints. Their differences under the commutator are distinct monomials of individual degrees below $q$, independent as functions on the full grid. Every pullback has difference zero. Thus, with $U_0=b-a_0+1$ and $V_0=b-b_0+1$,
$$
\dim S_b(N_m\cap K_j)-\dim S_b(N_m)\ \ge\ 2U_0V_0-V_0^2 .
$$
For $b\ge q$ the same non-descending witnesses remain valid. The count above is a finite-dimensional bound. It does not prove that a positive normalized gap survives in a limit of covers.

## Checks

Run `python3 -B sharp.py` and compare [sharp.log](sharp.log). The [checker](sharp.py) computes the ranks of the projected systems at the two sides of each lower-level threshold in five fields. Independently it traces 32 deterministic sample walks each in $\mathbb F_{64}$ and $\mathbb F_{81}$, using matrices modulo $z^4$. It checks both commutator differences at every parameter and recovers the degrees by field moments on 64 full lines per field. The sample walks do not exhaust the groups. These are independent finite tests of the written proof. No new Lean verification is claimed.
