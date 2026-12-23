# Note 216 · When can the two round tests disagree?

**Finding 58 concerns certificates of lower bounds.** Two consecutive *exact* message laws fail both tests at every grid point and every threshold above the least message, because both tests discount the numerical integrals. With the exact first input, there is nevertheless a certificate accepted by the paper and rejected by Lean at *all* those points and thresholds. The other direction requires missing input mass. The sharp uniform relative deficit at which this direction can first fail lies between $1.0000025\cdot10^{-9}$ and $1.00002\cdot10^{-9}$.

The [earlier follow-up](https://github.com/Deicyde/crypto-notes-audit/blob/19ff4a5cbb110f0975c19351330815c4dcce83a1/proof-followups/finding-58/README.md) explained how to replace the tables. Here the question is whether one can **keep the same two tables**. None of the distinctions below invalidates the bisection bound. [A separate construction](Covariance.md) realizes the ideal endpoint law by a finite local rule.

## Scope and units

Compare [the printed inequality (7.7)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L104-L119) with [LeadsTo applied to the same input twice](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Rounds.lean#L148-L172). Use red as the favorable color. Reflecting all field coordinates and swapping colors gives the blue version, with the reflected central threshold and the same pin probability after reflection. See the [field, messages and labels](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L14-L41) and [color convention](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Messages.lean#L15-L39).

Use integer indices $x,z$, $\delta=1/32$, $d(x)=\delta\phi_1(\delta x)$ and $\kappa=1-2\cdot10^{-9}$. All tables are nonnegative on the eleven messages and have total at most $d(x)$ at each $(x,z)$. In [Lean units](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Rounds.lean#L21-L30) an entry $A(x,z;m)$ equals $\delta$ times the paper entry at $(\delta x,\delta z)$. Write $R_m(A)$ for $\delta$ times the printed right side, and $U_m(A)$ for Lean's right side. Both bound the target mass at messages at least $m$. Below, $-4\le m\le 5$. The total cap handles $m=-5$.

The [two grid weights](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Grid.lean#L18-L33), [three summation ranges](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/GridSums.lean#L16-L24) and [pinned-label substitution](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Rounds.lean#L104-L115) give the following description of $U_m$. In $R_m$ restrict the three inner indices $i,j,y$ to $[-176,176]$, multiply by one more $\kappa$, and for pinned labels put the entire mass $d$ at $-5$ in each incoming table. Pinning fixes the outgoing message independently of incoming messages. Consequently, whenever the input totals are full, $U_m$ equals $\kappa$ times the restricted $R_m$. This comparison uses all output indices and the unrestricted sums in the mathematical lemma, before the [C program's further omissions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L135-L141).

## 1. What happens for the actual recursions?

Let $T_k(x,z;m)=\delta P_{\mathbf 1\{L^k_e=m\}}(\delta x,\delta z)$ using the [branch density and integral recursion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L51-L67) and [least-initialized process](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L121-L131). This is the process represented by [favor](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Monotone.lean#L5-L14). The same argument applies to the physical messages $M^k_e$ initially zero, although their initial table is ineligible as a starting certificate in the printed lemma. Write $t_{k,m}$ for the tail of the table starting at $m$.

In both cases the total is $d(x)$, and $t_{k+1,m}(x,z)>0$ at every finite point. The favorable pin alone gives strictly positive weight. In fact, pointwise,

$$
0<U_m(T_k)\le \kappa R_m(T_k),\qquad
R_m(T_k)<(1-1.1\cdot10^{-10})\,t_{k+1,m}.
$$

To see the strict discount, use the [Poisson estimate and positive mixtures](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L81-L102). The precision of every one-dimensional Gaussian in the three integrations is at most $8183/9+64<974$. With $\theta=9.8\cdot10^{-10}$ and $q=\kappa(1+2\theta/(1-\theta))$, each discounted grid sum is at most $q$ times the corresponding integral. For each fixed $y$ compare the two inner sums one at a time, using nonnegativity. This gives at most $q^2$ times the exact inner expression for the next tail. The outer sum applied to that exact expression gives the third factor. The rational check below verifies $q^3<1-1.1\cdot10^{-10}$. This reasoning works at each finite round. It uses the Gaussian structure of the exact law and does not assume this smoothness for an arbitrary certificate.

Now take the exact $T_0$ with all mass at $-5$. For the target prescribe **every** higher tail equal to $R_m(T_0)$ and the total equal to $d$. Nested tails and the preceding bound give a nonnegative table by differencing. Every paper inequality holds, while every higher-threshold Lean inequality fails, since $0<U_m(T_0)\le\kappa R_m(T_0)<R_m(T_0)$. This example extends to the paper's full sequence by putting all later mass at $-5$. The target is a lower bound on the true law. It is not the exact law.

## 2. An exact criterion in the other direction

Fix any array of input totals $0\le a(x,z)\le d(x)$. Let $V(a)$ denote the favorable pin's contribution to $R_m$ with these totals. It is independent of the message allocation and of $m$ in the indicated range. Write $V=V(d)$ and $V_{\rm box}$ for its restriction to the three retained index ranges. Both are positive. All sums converge by comparison with Gaussian sums.

**For these fixed totals, every input allocation and target passing Lean's test passes the paper's test if and only if**
$$
V(a)(x,z)\ \ge\ \kappa V_{\rm box}(x,z)\qquad\text{for every }x,z.
$$

Sufficiency follows term by term for unpinned labels and by the displayed comparison for pins. Conversely, if the comparison fails at one point, allocate every input total at $-5$. At threshold $+5$ only the favorable pin can contribute, because the two unpinned updates on $(-5,-5)$ are $-4$ and $-5$. At the exceptional point put target mass $\kappa V_{\rm box}$ at $+5$ and fill to $d$ at $-5$. Use only $-5$ elsewhere. The fill is nonnegative by Section 1 applied to the full least input. All Lean inequalities hold, as the favorable pin contributes to every higher threshold. The paper fails at $+5$. Both input and target are valid lower bounds on the least-initialized true laws at rounds zero and one, respectively. This also follows from [the induction in Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Rounds.lean#L148-L172).

Now require only $a(x,z)\ge\alpha d(x)$ everywhere, for $0\le\alpha\le1$. The exact uniform threshold for the implication is
$$
\alpha_*^2=\kappa\sup_{x,z\in\mathbb Z}\frac{V_{\rm box}(x,z)}{V(x,z)}.
$$
Indeed $V(a)\ge\alpha^2 V$, with equality for $a=\alpha d$, since each summand has two input factors. Thus the implication holds for all such inputs precisely when $\alpha\ge\alpha_*$. The supremum need not be attained. A deficit of exactly $1-\alpha_*$ is still safe. Any larger uniform allowance admits a counterexample. Tables set to zero outside a finite box need not satisfy a positive uniform lower bound on the whole grid.

## 3. Locating the sharp uniform threshold

Up to a common positive factor, the summand of $V(x,z)$ at $(i,j,y)\in\mathbb Z^3$ is
$$
\exp\left(-\frac{i^2+j^2}{2048}-\frac29(x-\beta u)^2-\frac29(y-\beta z)^2\right)
\lambda_2((u+y)/32),\qquad
u=i+j,\quad v=i-j,\quad \beta^2=4087/8192.
$$

**A uniform lower bound on the omitted fraction.** Fix $u,y$. The variable $v$ has the parity of $u$ and weight proportional to $\exp(-v^2/4096)$. The box requires $|u|+|v|\le352$. On each side it omits at least the ten terms with $|v|=354+2j$ for even parity or $353+2j$ for odd parity, $0\le j<10$. The full sum over that parity is at most $1+32\sqrt\pi<58$. Here and below use $\sum_{k\in\mathbb Z}e^{-c(k-t)^2}\le1+\sqrt{\pi/c}$ by bounding a nearest term by one and each remaining term by the adjacent unit integral toward the mode. Therefore, for all outputs,
$$
1-\frac{V_{\rm box}}{V}\ \ge\ \frac{2}{58}\sum_{j=0}^9 e^{-(354+2j)^2/4096}>5.5\cdot10^{-15}.
$$

**An upper bound at one output.** At $(x,z)=(0,128)$ the unsigned exponent is
$$
v^2/4096+u^2/9+2(y-128\beta)^2/9,\qquad 90<128\beta<91.
$$

The full weight in this normalization exceeds $770$ already on $|u|\le7,\ |v|\le90,\ u\equiv v\bmod 2,\ 84\le y\le96$. There the pin probability exceeds $0.99$ since $(u+y-115/2)/4\ge39/8$ and a standard normal upper tail at $t>0$ is at most $e^{-t^2/2}$ by the exponential moment bound. For the finite sum use $e^{-w}\ge(1-w/64)^{64}$ on each of the three nonnegative terms $w\le64$, taking the worse endpoint 90 or 91 for each $y$.

For the omitted weight discard the pin probability and use
$$
\frac{v^2}{4096}+\frac{u^2}{9}
=\frac{4105}{9\cdot4096}\left(j+\frac{4087i}{4105}\right)^2+\frac{4i^2}{4105}.
$$
The respective lattice sum bounds for the shifted $j$, residual $i$ and $y$ factors are $7,59,5$. Each of the four signed $i,j$ tails starts at most at $e^{-4\cdot177^2/4105}<6\cdot10^{-14}$ for the residual factor, then has consecutive ratios at most $e^{-4\cdot355/4105}<0.71$. Either $y$ tail starts below $e^{-2\cdot86^2/9}<10^{-60}$ with ratio below $1/2$. A union bound gives omitted weight below
$$
4(6\cdot10^{-14})\frac{7\cdot5}{1-0.71}+4\cdot10^{-60}\cdot7\cdot59<2.9\cdot10^{-11}.
$$
The fraction omitted here is below $3.8\cdot10^{-14}$. Using both bounds in the supremum and comparing squares gives
$$
\boxed{1.0000025\cdot10^{-9}<1-\alpha_*<1.00002\cdot10^{-9}.}
$$

## Reproduction and limits

Run **python3 -B normalization.py** and compare with [normalization.log](normalization.log). [The script](normalization.py) uses rational arithmetic, elementary bounds on $\pi$, positive Taylor sums for $e^x$ and an odd Taylor lower bound for $e^{-x}$. It checks the constants and finite sums. The universal implications, infinite sums and comparison with the source are written arguments. This is a statement about the one-round mathematical tests, with no requirement that the example tables be produced by either program. It gives no evidence of an unsound lower bound.
