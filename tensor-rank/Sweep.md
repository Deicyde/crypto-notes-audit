# Finding 61 · The actual sampler can lose information

**The two conditional entropies can differ even with the authors' uniform choices at every step.** The first possible number of arguments of the map is $d=3$, corresponding to a four-linear form. At every $d\ge3$ both the value and jet discrepancies can grow linearly with analytic rank, for fixed $d$ and fixed field. The coefficients in the examples below can be very small. They do not violate either lower bound.

The [sharpness analysis](Sharp.md) gives the exact per-stage suprema and proves that the worst total jet loss divided by analytic rank tends to $1/32$ with the arity.

The previous follow-up used a different sampler with the same recorded law. Here we use exactly [the printed random experiment](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L23-L50), [the formal uniform sweep](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L35-L45), and [the original degree bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Degrees.lean#L11-L18). The [improved upper budget](Exponent.md) for the sum of the jet discrepancies in this experiment is $2r/63$, with $r$ the analytic rank.

## Which missing information matters?

Following the paper, write $Q=|K|\ge4^{(d+1)^2}$, $s=2^d$, $Y_i=(u,\alpha,f_{>i})$, and $Z_i=(u,\widehat p_{>i})$. Here $u$ is the uniform starting zero and $\widehat p_j=f_j(\alpha+e)$ records all square-free Taylor coefficients at $\alpha$, with $e_j^2=0$. Its constant coefficient is $p_j$. For either output $X_i=p_i$ or $X_i=\widehat p_i$, the difference between [the summary](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Family.lean#L75-L87) and [the full conditioning](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L46-L50) is
$$
\Delta_i(X)=H_Q(X_i\mid Z_i)-H_Q(X_i\mid Y_i)=I_Q(X_i;Y_i\mid Z_i)\ge0.
$$

**Revealing $\alpha$ alone costs exactly zero.** For each fixed $a\in K^d$, translate all polynomials by $t\mapsto t+a$. This preserves every individual degree bound and identifies each stage's polynomial solution space bijectively with the one for its translated tail. The [stage equations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L56-L69) are polynomial identities. Induction from the last step therefore preserves the full law, including $u$. The translated tuple $f(\alpha+t)$ and $u$ are independent of $\alpha$, and the recorded jets are just their square-free coefficients. We can work at the origin, retaining all coefficients of the translated tail for the stronger conditioning.

In particular $\Delta_i=0$ for both outputs at $i=d$ and at $i=d-1$ when present. The only possible later polynomial is $f_d$, of degree below two in each variable, whose translated coefficients are **all** visible in its jet. This covers every step when $d\le2$.

## A pair of small witnesses

Take $d=3$ and the five-dimensional dot product map $(x,y,z)\mapsto (x\cdot y)z_1$, padded with zero outputs. Start with $u_1$ the fifth basis vector and $u_2=0$. Choose $f_3$ the constant first basis vector. These choices have positive probability. The last coordinate of $f_2$ is forced to zero and its first four coordinates $b$ are unconstrained. Write $a$ for the first four coordinates of $f_1$. The remaining polynomial equation is $a\cdot b=0$.

| $b(t)$, with hidden parameter $c$ | What the first sample must satisfy | One valid $a(t)$ |
|---|---|---|
| $(t_1,t_2,t_3,c t_1^2)$ | $[t_1]a_1=-c\,a_4(0)$ | $(-ct_1,0,0,1)$ |
| $(t_1,t_2,t_3^2,c t_3^2)$ | $a_3(0)=-c\,a_4(0)$ | $(0,0,-c,1)$ |

Varying $c$ does not change the recorded later jets. In the first row it changes which jets are possible next. In the second it changes even the possible values. The displayed solutions have positive probability under uniform sampling. Thus these are distinct conditional distributions of the real sweep. The following calculation avoids conditioning on a single, exceptionally unlikely polynomial.

## Quantitative examples at every $d\ge3$

Put $m=d+2$, $D=d+1$. Take $K^m$ for every input and output and
$$
F(x,y,z_3,\ldots,z_d)=(x\cdot y)\left(\prod_{j=3}^d (z_j)_1\right)e_1.
$$
Its zero probability is $P_0=1-(1-Q^{-m})(1-Q^{-1})^{d-1}$, so $0<r=-\log_Q P_0\le1$ by [the map definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/prelim.tex#L3-L10).

Consider the event visible in $Z_1$ that $u_1\ne0$, $u_1\cdot u_2=0$, and each later first-coordinate jet for $j\ge3$ is nonzero. Its probability is
$$
\pi=\frac{(1-Q^{-m})/Q}{P_0}(1-Q^{-s})^{d-2}.
$$
Indeed on this starting event all steps $j\ge3$ are unconstrained. Their jets are uniform since the degree bounds include all square-free monomials. A nonzero jet implies a nonzero polynomial. We cancel the resulting product in the **polynomial ring**, which is a domain. Cancellation in the jet algebra would be invalid.

Now $f_2$ has independent uniform coefficients in $u_1^\perp$. Choose a basis $h_1,\ldots,h_D$ there using only $u_1$, and write $b$ for the coefficient vector of $f_2$ in that basis. Write $a=(f_1\cdot h_j)_{j=1}^D$. The map to these $D$ coordinates is onto and has a constant linear right inverse, since the $h_j$ are independent. Thus every bounded solution of $a\cdot b=0$ lifts without increasing degree. Conditional on the full tail, $a$ is uniform over this solution space. Any information carried by its value or jet lower-bounds the information carried by the corresponding output of $f_1$.

Require $b(0)=0$, of probability $Q^{-D}$. Write $v_i=[t_i]b$, $c_i=[t_i^2]b$. The $v_i$ are independent uniform vectors visible in $Z_1$. The $c_i$ are independent uniform vectors even after $Z_1$ is revealed.

### Jet loss

First require the $d$ vectors $v_i$ to be independent, an event of conditional probability
$$
P_d=\prod_{j=0}^{d-1}(1-Q^{j-D}).
$$
The linear coefficients of $a\cdot b=0$ constrain $a(0)$ to a known line. In fact it is uniform on the whole line even given $Y_1$. To see this, write $b=\sum_i t_i A_i$ by assigning each monomial to one of its factors. The $d$ rows $A_i$ at zero are the $v_i$. The vector of signed maximal minors annihilates every row and is nonzero at zero, giving the desired solution. The total degree of each row is at most $d(B_2-1)$, so all minors have total degree at most $d^2(B_2-1)<B_1$. Uniformity now follows by linearity.

Choose a nonzero generator $w$ of that known line. The $d$ scalars $w\cdot c_i$ are uniform and independent given $Z_1$. Whenever $a(0)\ne0$, all are recovered from the new jet using
$$
a(0)\cdot c_i+([t_i]a)\cdot v_i=0.
$$
On the complementary event at most $d$ units of their entropy remain. The complementary probability is $1/Q$. Averaging gives
$$
\boxed{\Delta_1(\widehat p)\ge\pi Q^{-D}P_d\,d(1-Q^{-1})>0.}
$$

### Point loss

Instead require $v_1,\ldots,v_{d-1}$ independent and $v_d$ in their span. This has probability $P_{d-1}Q^{-2}$, with the same product definition. Make a linear change of variables determined by these vectors so that the coefficient of the last variable $T_d$ vanishes. Explicitly, for $v_d=\sum_{i<d}\beta_i v_i$, use $T_i=t_i+\beta_i t_d$ and $T_d=t_d$.

The coefficient $c=[T_d^2]b$ is uniform given $Z_1$. It contains $c_d$ with coefficient one, plus terms involving the other pure squares and known mixed coefficients. The value $a(0)$ belongs to the known two-dimensional annihilator $W$ of $v_1,\ldots,v_{d-1}$, and the pure square equation also forces $a(0)\cdot c=0$.

With conditional probability $1-Q^{-2}$ the restriction of $c$ to $W$ is nonzero. On this good event its kernel in $W$ is a uniform random line among $Q+1$ lines. Given the full tail, $a(0)$ is uniform on that line. Indeed write
$$
b=\sum_{i<d}T_i A_i + T_d^2 A_d.
$$
The rows at zero are $v_1,\ldots,v_{d-1},c$. The preceding minors argument applies. Changing variables and back preserves the total degree bound, so no original per-variable cutoff is breached.

Given the good event, the new point reveals this random line exactly unless the point projects to zero, of probability $1/Q$ independently of the line. The good event is a function of the full conditioning $Y_1$. By the mutual information chain rule, its contribution is a lower bound after multiplication by its probability. Thus
$$
\boxed{\Delta_1(p)\ge \pi Q^{-D}P_{d-1}Q^{-2}(1-Q^{-2})(1-Q^{-1})\log_Q(Q+1)>0.}
$$

## Scaling and limits

Take any number of independent coordinate blocks of $F$, with separate output blocks. The starting zeros and the polynomial solution spaces factor. The blocks share $\alpha$, but after translation the full polynomial tuples are independent across blocks and jointly independent of $\alpha$. Thus both conditional differences add exactly, as does analytic rank by multiplication of zero probabilities. At fixed field and arity the linear order in $r$ cannot be replaced by $o(r)$. The bounds above make no claim of a uniform lower coefficient as the field or the arity grows.

[The authors' proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L71-L96) uses the stronger estimate before dropping information. These examples establish strictness of that step. Neither changes the proof's direction.

Run `python3 -B sweep.py` and compare [sweep.log](sweep.log). The checks cover the small witnesses at a field above the actual threshold, the coefficient identities, cofactor lifts and finite line counts. The entropy and scaling arguments are written proofs.
