# Note 195 · Exact dimensions on the first noncommutative trace quotient

For the spaces in the [decomposition](Duality.md), the third trace level has
$$
\dim W_{1,1}=
\begin{cases}
8 & p=2,\\
10 & p=3,\\
8 & p\ge5,
\end{cases}
\qquad
\dim W_{s,0}=\dim W_{0,s}=
\begin{cases}
\binom{s+2}{2} & 0\le s\le p-2,\\
p^2 & s\ge p-1.
\end{cases}
$$
In particular $\dim W_{1,0}=3$ for every odd prime. These are dimensions over $\mathbb F_q$, where $q=h^2$ and $h>2p$ is a power of the prime $p$. The line parameters are in $\mathbb F_p$.

## Coordinates and line tests

Identify $D_3=G/K_3$ with the [image after applying the trace](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L47-L49) and reducing modulo $z^3$. Use $U,V$ for the reductions of $u_1(1),u_2(1)$ **in the target** of the trace. Equivalently, take the source classes of steps with trace one. The source step of size one can itself have trace zero.

Write $(x,y,z_0)\in\mathbb F_p^3$ for the two trace positions and the upper-left coefficient of $z^2$. Abbreviate $z_0$ to $z$ in what follows. The [level-three coordinates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Surface.lean#L65-L101) and [step matrices](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L7-L17) give right actions
$$
U^\lambda:(x,y,z)\mapsto(x+\lambda,y,z),\qquad
V^\lambda:(x,y,z)\mapsto(x,y+\lambda,z+x\lambda).
$$
Indeed $x^h=x$ on the prime field. These coordinates range over the entire cube. The two generators reach every position and their commutator adds one to the height while preserving position.

Let $W_{s,t}$ consist of functions $D_3\to\mathbb F_q$ whose restrictions along these $U$ and $V$ lines are polynomials in $\lambda\in\mathbb F_p$ of degrees at most $s$ and $t$ respectively. Set $c=z-xy$. A $U$ line fixes $(y,z)$ and varies $x$, and a $V$ line fixes $(x,c)$ and varies $y$. The involution $(x,y,z)\mapsto(y,x,xy-z)$ exchanges the families. All polynomial representatives below have degree below $p$ in each independent coordinate, using $u^p=u$ for arguments in the prime field.

## One degree bound is zero

Constancy on $V$ lines gives a function $g(x,c)$. Taking $y=0$ in the $U$ test gives
$$
g(x,c)=\sum_{i=0}^s x^i A_i(c)
$$
when $s\le p-2$. Substitute $c=z-xy$. For each $i$ put $j=s+1-i$. The coefficient of $x^{s+1}y^j$ must vanish. It equals $(-1)^j[T^j]A_i(z+T)$. Indeed the other indices $i'$ contribute powers $x^{i'+j}$ with $0<|i'-i|<p-1$, so none reduce to the same power. The $y$ powers already have degree below $p$.

If $A_i$ had degree $k\ge j$, the displayed coefficient would have a nonzero leading term of degree $k-j$ in $z$, since $\binom{k}{j}$ is nonzero modulo $p$ for $k<p$. Thus $\deg A_i\le s-i$. Conversely every monomial $x^ic^k$ with $i+k\le s$ passes both tests. They are independent on the full $(x,c)$ grid. For $s\ge p-1$, arbitrary functions of $(x,c)$ work.

## Both bounds equal one

For $p=2$ every function works. For $p=3$ being affine on a line means its three values sum to zero. Take the bipartite graph whose vertices are the two families of lines and whose edges are the points. It is connected because $U,V$ generate the group. Negating the equations of one family gives its oriented incidence matrix. Its left kernel consists exactly of constants, so its rank is $2p^2-1$. The dimension is $27-17=10$.

Suppose $p\ge5$. Write the restrictions at $y=0,1$ as $a(z)+xb(z)$ and $A(z)+xB(z)$ respectively. Interpolation along the $V$ lines forces
$$
f(x,y,z)=(1-y)\bigl(a(z-xy)+x b(z-xy)\bigr)
+y\bigl(A(z+x(1-y))+x B(z+x(1-y))\bigr).
$$
Before reduction the degree in $x$ is at most $p$, so reducing $x^p$ to $x$ leaves the quadratic and cubic coefficients unchanged. Both must vanish. For $y\ne0,1$, divide each by $y(1-y)$. Denoting ordinary derivatives in $z$ by primes gives
$$
0=\tfrac12(ya''+(1-y)A'')-b'+B',
$$
$$
0=\tfrac16(-y^2 a'''+(1-y)^2 A''')+\tfrac12(y b''+(1-y)B'').
$$
These are polynomial identities since the degrees in $y$ are at most two and there are at least three available values. The first gives $A''=a''$ and $b'-B'=a''/2$. Evaluating the second identity at zero and one now gives $B''=-a'''/3$ and $b''=a'''/3$. Differentiating the first relation between the slopes then gives $2a'''/3=a'''/2$, hence $a'''=0$.

Thus $a$ is at most quadratic, $A-a$ and $b$ are affine, and only the constant term of $B$ remains free. This leaves at most $3+2+2+1=8$ parameters. Eight independent functions passing both tests are
$$
1,\quad x,\quad y,\quad z,\quad xy,\quad xz,\quad zc,\quad yc.
$$
Independence follows by expanding $c=z-xy$ and comparing monomials.

## Independent rank check

Run `python3 -B firstlayer.py` and compare [the log](firstlayer.log). The [checker](firstlayer.py) forms the equations directly on the $p^3$ point values. On each line a bound $d<p-1$ is equivalent to zero moments against the powers $0,\ldots,p-2-d$. Those powers pick out the coefficients of degrees $p-1$ down to $d+1$ by the field power sums. The matrices have prime-field entries, so their ranks are unchanged over $\mathbb F_q$. The check covers small primes. The general formulas are written proofs.
