# Note 195 · Counts above the threshold and limits along the diagonal

Write $q=h^2$, $Q=q/p$ and $d=2h$ as in [the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L35). We use [the same notation as the threshold proof](Uniform.md). Here $b$ is the allowed degree on each line, with $0\le b<q$. The paper's matrix has $b=d$. Other degrees give other matrices.

* In characteristic two, the limit along $N_m\cap K_m$ is exactly $\max(0,q(2b+2-q))$ for **every** degree. It can vanish even though the extra solutions in [Sharp](Sharp.md) already exist at each finite level $m\ge4$.
* For any characteristic we obtain the same limit in two ranges and an exact relation between the high and low degrees on every finite cover.
* At $m=2,j=3$ we give a finite formula for the **whole dimension** at every degree in every characteristic. For example, over the field of 81 elements it jumps from 729 at degree 26 to 842 at degree 27. Of those 842 dimensions, 784 come from the base grid and 58 are new.

## 1. Complementary degrees

Write $S_{-1}=0$ and $\nu_{-1}=0$. On any of the grid covers with $n$ sheets, let $X$ and $Y$ be the subspaces of functions satisfying only the row or only the column conditions at degree $b$. Each has dimension $nq(b+1)$ in an ambient space of dimension $nq^2$. Put $c=q-2-b$.

Under the ordinary sum of products over all points, $X^\perp$ is exactly the row space at degree $c$, and likewise for columns. On each line, products have degree at most $q-2$, so their sums vanish by the field power sums. The dimensions add up to the full line length. Consequently
$$
\dim(X\cap Y)=\dim X+\dim Y-nq^2+\dim(X^\perp\cap Y^\perp).
$$
Dividing by $n$ gives the identity
$$
\boxed{\nu_b=q(2b+2-q)+\nu_{q-2-b}.}
\tag{1}
$$
No regularity assumption is needed. The same identity holds for different row and column caps, with the corresponding two complements and $2b$ replaced by the sum of the caps.

Apply (1) at $N_m$ and $N_m\cap K_j$. Write $B=b_{\rm new}(m)$ from [Uniform](Uniform.md) and $t_j=[H:H\cap K_j]$. For $j\ge3$,
$$
\nu_b(N_m\cap K_j)-\nu_b(N_m)/t_j
\ \ge\ (1-1/t_j)q(2b+2-q).
\tag{2}
$$
Equality holds **exactly** for $b\ge q-1-B$. Indeed the difference after subtracting the right side is the analogous left side at degree $c$. It vanishes precisely when $c<B$. This gives a second sharp threshold. For $q=81,\ m\ge4$ the low equality lasts through 20 and the high equality starts at 59.

## 2. Limits and a finite versus asymptotic distinction

For any sequence of finite-index normal subgroups of $G$ contained in $H$ and lying in $K_j$ with $j$ tending to infinity, the following limits hold.
$$
\lim\nu_b=
\begin{cases}
0 & 0\le b<Q,\\
q(2b+2-q)&q-Q-1\le b<q .
\end{cases}
\tag{3}
$$
The [paper's block argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L47-L57) works up to $Q-1$. Vanishing on one block gives $Q$ zeros on every line meeting that block, so it propagates to the neighboring blocks. Thus $\nu_b\le q^2/[G:K_j]$, which tends to zero. Now apply (1) to obtain the second range, including the case $c=-1$.

For $p=2$, $Q=q/2$ and the two ranges meet at $Q-1$ with value zero. In particular over the field of 64 elements on $N_m\cap K_m$, the first extra solution occurs at degree **24** for every $m\ge4$. The normalized dimension still tends to zero through degree **31**. Its first positive limit is **128** at degree **32**. This fully determines the diagonal limit for each changed matrix in characteristic two. Formula (3) leaves a middle range for odd primes.

At **fixed** $j\ge3$ the comparison is different. For each $b$ write $L_b$ and $L_{b,j}$ for the limits along $N_m$ and $N_m\cap K_j$. They exist by the same [monotonicity proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L37-L45) for every degree. Put $B=Q-2h/p$, the common threshold for $m\ge4$. For $b<B$ we have $L_{b,j}=L_b/t_j$. For larger $b$ one lower bound is
$$
L_{b,j}\ \ge\ \frac1{t_j}\sum_{i=0}^{\min(p-1,\lfloor b/B\rfloor)} L_{b-iB}.
\tag{4}
$$
Indeed, multiply pullbacks of solutions at degree $b-iB$ by the $i$-th power of [the witness](Sharp.md) of degree $B$. Over each point the trace commutator shifts this witness by one, so it takes at least $p$ distinct values. A polynomial of degree less than $p$ vanishing at all of them has zero coefficients. Hence the indicated sum of spaces is direct already at finite levels. Normalize by the index formula and pass to the limit.

For example, $L_{b,j}-L_b/t_j\ge 1/t_j$ for $b\ge B+2h-1$ by the [one-degree improvement](https://github.com/Deicyde/crypto-notes-audit/blob/99c419058fef5b22b5406e0121bbfbfd27107989/grid-covers/Degree.md) on an arbitrary fiber. At $b\ge B+2h$ this improves to $4/t_j$ by the same report. These bounds do not determine the first strict inequality for the limits.

## 3. Exact reduction at the base level

At $m=2$ the points of the trace cover for $j\ge2$ are all triples $(x,y,\xi)$ with $\xi\in D_j=G/K_j$ of position $(\tau(x),\tau(y))$, where $\tau$ is the trace. Use the [target generators](Uniform.md) $U,V$ of $D_j$. Let $W_{s,t}(D_j)$ consist of functions from $D_j$ to the construction field with degrees at most $s,t$ on the right steps by $U^\lambda,V^\lambda$ respectively, for $\lambda\in\mathbb F_p$. A negative cap means the zero space.

For $0\le i<Q$ put $s_i=\lfloor(b-i)/Q\rfloor$. Then
$$
\boxed{\dim S_b(N_2\cap K_j)=\sum_{0\le i,k<Q}\dim W_{s_i,s_k}(D_j).}
\tag{5}
$$
At fixed $\xi$, each coordinate ranges over one trace fiber with $Q$ elements. Write the function uniquely as $\sum_{i,k<Q}x^iy^k f_{ik}(\xi)$ on these rectangles. A basis for univariate polynomials of degree below $q$ is $x^i\tau(x)^a$ for $0\le i<Q,\ 0\le a<p$. The leading degrees $i+Qa$ are all different and exhaust the possible degrees. Keeping just the terms of degree at most $b$ therefore amounts to giving the coefficient at $x^i$ degree at most $s_i$ as a function of the trace.

On a row the trace position varies along one $U$ line and $y$ stays fixed. The coefficient at $x^i$ is $\sum_k y^k f_{ik}(\xi)$. The same condition holds at every $y$ with the prescribed trace. Interpolation in these $Q$ values gives the $U$ condition for each $f_{ik}$ separately. Interchanging the coordinates gives the $V$ condition. Every step is reversible, proving (5). Since the list of $s_i$ takes at most two consecutive values this sum only requires up to four small dimensions.

For $j=3$, [the closed formula](AllCaps.md) evaluates every summand. In particular, for odd $p$ and $Q\le b<2Q$ put $a=b-Q+1$. The result becomes
$$
(Q-a)^2+6a(Q-a)+
\begin{cases}10a^2&p=3,\\8a^2&p\ge5.\end{cases}
$$
The [direct low-degree calculation](FirstLayer.md) gives an independent derivation of these coefficients. At $p=2$ equations (1) and (2) already give the whole answer for $m=2$ and **any** $j\ge2$. It is $(b+1)^2$ below $Q$ and $t_jq(2b+2-q)+(q-1-b)^2$ from $Q$ on.

## Independent check

The [elimination script](duality.py) works in coordinates $(x,y,c)$ with $c$ the column height in $D_3$. In row coordinates write $c=t-\tau(x)\tau(y)$. The column-compatible monomials $x^iy^k c^r$ have $i<q,\ k\le b,\ r<p$. Substitute for $c$, reduce the two position exponents using $X^q=X$ and retain only row terms with $x$-degree above $b$. The kernel of this map gives exactly the desired dimension. All coefficients are in the prime field, so taking its rank there is sufficient. The computation uses no decomposition into $W_{s,t}$.

Run **python3 -B duality.py** and compare [the log](duality.log). This independently checks all 64 and all 81 caps at $m=2,j=3$ in the two example fields. The general identities and limits are written proofs.
