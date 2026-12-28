# Note 211 · Can a joint entropy bound replace the individual tests?

**The joint bound does not imply the individual tests, even in dimension two with the exact distribution of each argument from the published sampler.** We keep the uniform starting zero and every polynomial equation. The joint entropy bound holds with equality. Both individual tests at the first argument fail by more than $1/64$ of a field element, counting a jet at one quarter of its entropy. The jet shortfall is as large as the other step’s rank permits. Independent copies make both failures arbitrarily large. With three arguments, the intermediate growth estimate used in the induction can itself fail.

Earlier [tests of the recorded data](Lifts.md) allowed records with no polynomial realization. Here every record has one. The example changes how the two arguments are sampled together. It does not challenge the [uniform conditional draws][sweep] used for [Theorem 1.1][main].

## What follows in each direction

Use the [paper's numbering][paper] with $d=2$, $k=3$, $Q=|K|\ge4^9$, [tolerance][degrees] $\eta=1/32$, and degree bounds $1024,2$ in each variable. Write $X,Y$ for the jets of the two arguments at the common random center. A [jet][ring] has four coefficients, those of $1,e,h,eh$ with $e^2=h^2=0$. Write $x,y$ for their constant terms. All entropies use base $Q$.

Write $u=(u_1,u_2)$ for the starting zero. For two inputs in $K^2$ the [individual conditions][family] at step one are

$$
H(x\mid u,Y),\quad H(X\mid u,Y)/4 \quad\text{both at least}\quad 2-(1+\eta)\rho_1,
$$

where $\rho_1$ is the expected rank of $F(\cdot,y)$. Step two uses $y,Y$, conditions on $u$ alone, and uses the expected rank $\rho_2$ of $F(u_1,\cdot)$. The [chain rule][chain] immediately gives

$$
H(X,Y\mid u)/4\ge 4-(1+\eta)(\rho_1+\rho_2).
$$

Conversely the polynomial stage equation $F(u_1,Y)=0$ confines each coefficient of $Y$ to the same kernel, so $H(Y\mid u)/4\le 2-\rho_2$. Subtracting gives a possible shortfall of at most $\eta\rho_2$ in the first normalized jet test. We reach this bound below.

## The exact cost of zero constant terms

Take $F(v,w)=(v_1w_1,v_2w_2)$. For each coordinate $j$ independently, the starting pair $(u_{1j},u_{2j})$ is uniform on the $2Q-1$ pairs with product zero. Write

$$
r=\Pr(u_{1j}\ne0)=\frac{Q-1}{2Q-1},\qquad a=1-r,\qquad z=Q^{-4}.
$$

Here $r$ is just a probability. In the [genuine sweep][sweep], $Y_j$ is uniform when $u_{1j}=0$, and zero otherwise. The second polynomial has degree below two in each variable. Translating its four coefficients to the center is a bijection, so $Y_j=0$ exactly when that polynomial is identically zero. In that case $X_j$ is uniform because the allowed first polynomials map onto all jets. Otherwise $X_j=0$ because polynomials over a field have no zero divisors. These laws are the same at every center, and the two coordinate blocks are independent.

Both ranks are $2r$, since $a(1-1/Q)=r$. The point and normalized jet entropies at step two both equal $2a$. At step one both equal

$$
2(r+az)=2a-g,\qquad g=2a(Q^{-1}-Q^{-4}).
$$

This charges the event where $y_j=0$ but $Y_j\ne0$. Such a coordinate does not contribute to the point rank yet still forces $X_j=0$. The joint bound therefore permits exactly $E=r/8-g$ further normalized entropy loss.

## Change only the dependence between coordinates

All random polynomials in this construction are chosen **before** the independent uniform center. We can use polynomials of degree below two in each variable whenever a free first jet is needed. We describe copying and addition on these polynomials, which also gives the displayed operations on their jets at every center.

Change the sweep only when $u_{11}\ne0$ and $u_{12}=0$, an event of probability $ra$. Here $Y_1=0$, so $X_1$ is free. Keep $Y$ and the rule for $X_2$ unchanged. To avoid revealing to $X_1$ whether $Y_2=0$, form an auxiliary polynomial $W$ as follows.

* When $Y_2=0$, choose $W$ uniformly from the four-coefficient polynomials.
* Otherwise copy the polynomial for $Y_2$ with probability $1-z$ and set $W=0$ with probability $z$.

Given either value of the zero flag, $W$ is uniform. It is independent of $X_2$ given $u$ because $X_2$ depends on $Y_2$ only through that flag and uses separate randomness.

Choose a fixed subset of $K$ of size $\lfloor7Q/32\rfloor$. On the part where $u_{22}$ is in that subset, use $W$ as the polynomial for $X_1$. This part has probability $p=ra\lfloor7Q/32\rfloor/Q$, since $u_{22}$ is uniform when $u_{12}=0$. On the remaining part of probability $c=ra-p$, use $W+Z$ with independent noise specified below.

Both $(u,X)$ and $(u,Y)$ have exactly their original laws. Even each full scalar block $(u,X_j,Y_j)$ has its original law. The altered choice is in a free coordinate, so every [polynomial stage equation][equations] holds identically. The changed law is supported on valid histories. It does not choose the first polynomial uniformly given the second.

## Spending exactly the joint allowance

Let $b$ be the base-$Q$ entropy of a binary choice with probabilities $z,1-z$. Conditional on the copying part, the point and normalized jet losses given $u,Y$ are

$$
D_p=1-z-(1-Q^{-1})b,\qquad D_J=(1-z)(1-b/4).
$$

Indeed the zero polynomial leaves all four coefficients uniform. Otherwise the two possible outputs are distinct as jets and are distinct as points exactly when the constant term of $Y_2$ is nonzero.

For the noise part draw the coefficients of $1,t_1,t_2$ in $Z$ independently and uniformly. Vary the last coefficient independently along a mixture from uniform to zero. Translation preserves the last coefficient and leaves the other three jointly uniform given it. Thus the point loss is zero throughout. The normalized jet loss varies continuously from zero to $D_p/4$, since at the latter endpoint only the mixed coefficient can lose entropy and it has the same calculation as the constant term above.

For every allowed field,

$$
3/50<E<1/16,\quad 1/20<p\le7/128,\quad c>3/16,\quad
15/16<D_p\le D_J\le1.
$$

These follow from $r>255/512$, $a>1/2$, $ra\le1/4$, $g<2/Q$ and $b\le1/18$. In particular $0<(E-pD_J)/c<1/12<D_p/4$. Choose the noise mixture attaining this value. The joint inequality is now an equality. At step one the shortfalls below the individual requirements are

$$
g+pD_p-r/16>1/64 \quad\text{and}\quad
g+E-r/16=r/16=\eta\rho_2.
$$

For strict separation alone one can use fully uniform noise and keep slack in the joint inequality. Repeating independent blocks scales all entropies and ranks linearly, since the conditional laws are independent of the common center. Dimension one cannot give this separation for a nonzero scalar bilinear map with the same marginals and polynomial support. In that case at least one polynomial is zero and the two marginal laws given $u$ fix the joint law.

## Does the failure disappear after dropping information?

**It persists even in the exact point estimate used by the [rank argument][ranks].** At the first step that argument drops $u$ and all later slopes, retaining just $y$. Let $T$ be the event $x_1=y_2\ne0$ and write $t=\Pr(T)$. Copying gives

$$
t\ge p(1-Q^{-1})(1-z)>1/19.
$$

The last inequality follows by using $r>255/512$, $a>1/2$ and $\lfloor7Q/32\rfloor/Q>7/32-1/Q$. Given $y$, the point $x$ is in the kernel of $F(\cdot,y)$. When $T$ holds we must have $y_1=0$, so fixing $x_1=y_2$ costs one free coordinate. Reveal the event first and count the remaining choices. Its binary entropy is at most $t\log_Q(\mathrm e/t)<t/3$ because $19\mathrm e<64\le Q^{1/3}$. Therefore

$$
H(x\mid y)\le 2-\rho_1-t+H(T)<2-\rho_1-2/57.
$$

This misses the required lower bound by more than $2/57-1/32>1/300$. The example separates the aggregate condition from an actual input to the original proof, even though we have forgotten which starting zeros triggered the copying.

## The middle step can violate the growth inequality itself

The first step above only controls the final point. Here the [paper's growth estimate][growth] fails under the joint hypothesis at a step [used to bound a later rank][induction]. Take $d=3$, $Q\ge 2^{32}$, $\eta=1/96$ and $F(v,w,t)_j=v_jw_jt_j$ in two coordinates. Denote the starting zero by $(A,B,C)$, the jets by $(Z,X,Y)$ in that order, and their points by $(z,x,y)$. Normalize jet entropy by eight. Write

$$
M=3Q^2-3Q+1,\qquad s=Q(Q-1)/M,\qquad r=(Q-1)^2/M.
$$

There are $M$ starting zeros per coordinate. In the genuine sweep $Y_j$ is free unless $A_jB_j\ne0$. Next $X_j$ is free unless $A_j\ne0$ and the last polynomial is nonzero. Finally $Z_j$ is free unless both later polynomials are nonzero. A free jet is uniform. Each of the three expected ranks is $2r$. Per coordinate the rank probabilities are $r$ at the last step, $s(1-Q^{-1})$ in the middle and $(Q^2/M)(1-Q^{-1})^2$ at the first. The last formula holds because $x_jy_j$ can be nonzero only when $A_j=0$, in which case both are independent uniform points.

The joint normalized entropy is at least $6-6r-6/Q$. Indeed, at the last step the loss per coordinate from a free jet is exactly $r$. At the middle step it is at most $r+1/Q$, since an extra forced zero requires a free last polynomial to have zero point. At the first step it is at most $r+2/Q$ by the same argument for two free polynomials when $A_j=0$. These lower bounds on entropy hold even conditioning on all later polynomials and the center, so they also hold conditioning on the later jets.

Choose $S\subset K^\times$ of size $m=\lfloor3(Q-1)/16\rfloor-128$. Change the middle draw only on

$$
A_1\in S,\quad B_1\ne0,\quad A_2\ne0,\quad B_2=0.
$$

This has probability $p=s^2m/Q$. Here $Y_1=0$, $Y_2$ is free and $X_1$ is free. Apply the same copying rule to $X_1$ from $Y_2$, replacing $Q^{-4}$ by $Q^{-8}$ in the zero-flag correction. The degree bounds allow this since the copied polynomial has degree below two in each variable. The first argument remains entirely free on this event because both coordinates of $A$ are nonzero. Thus all polynomial identities, the individual jet laws given the start and all three ranks are retained. The joint normalized entropy loses at most $p$ since only one free jet is changed and the other free draws use separate randomness.

For $Q\ge2^{32}$,

$$
1/48-16/Q<p<r/16-6/Q.
$$

Indeed $1/3-1/Q<s<1/3$, $s>1/4$ and $m>3Q/16-130$ give the lower bound. For the upper bound use $m\le3(Q-1)/16-128$ and $r=s(1-1/Q)$. Thus the loss fits the total allowance $6\eta r=r/16$, even after charging $6/Q$.

Now $(A,B,y)$ is uniform on the zeros since the last point resamples $C$ from its exact conditional law. Consequently $H(B\mid A,y)=2-2r$. The event

$$
A_1\in S,\quad A_2\ne0,\quad y_1=0,\quad y_2\ne0
$$

is visible given $(A,y)$ and has probability at least $p(1-1/Q)$. Here $B_2=0$ and $B_1$ is uniform. Thus the guess $x_1=y_2$ is correct with probability at least $(1-1/Q)(1-Q^{-8})$ given **each** such $(A,y)$. The coordinate $x_1$ would otherwise be free in the point kernel. Revealing the error indicator and, on error, the correct value costs at most $h_Q(2/Q)+2/Q<6/Q$, where $h_Q$ is binary entropy in base $Q$. We used $h_Q(t)\le t\log_Q(\mathrm e/t)$. Off the event, keep the ordinary kernel bound.

It follows that the [shortfalls][step] satisfy

$$
\varphi_1-\varphi_2=H(B\mid A,y)-H(x\mid A,y)
\ge p(1-1/Q)(1-6/Q)>1/48-23/Q.
$$

But $\varphi_2=6-2\log_Q M$, so $\eta\varphi_2<1/48-(\log_Q2)/48$. This is strictly smaller since $1104\log_2 Q<Q$ throughout the range, by monotonicity of $Q/\log_2 Q$ there. Hence **$\varphi_1>(1+\eta)\varphi_2$**. This rules out importing the original induction unchanged under the weaker assumption.

## Effect on the proof

The [original construction][forward] proves the stronger individual bounds. The [rank calculation][ranks] invokes each individual point bound before dropping some conditioning, while the [defect calculation][defect] uses the joint bound. The example shows that any argument starting with only the joint bound must justify the rank estimate separately. It does not refute that estimate or the [halving conclusion][halving].

[The exact checks](points.py) verify the rational bounds and test the copying law and translation bijections over three small prime fields. They also check the uniform last-coordinate redraw over four primes and the middle-step inequalities at all 16 rounding classes from the threshold. The small fields test the identities only. The proof for every allowed field, including the continuity argument, is by hand. Compare [the output](points.log).

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L14-L35
[degrees]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Degrees.lean#L11-L18
[ring]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Taylor/Jets.lean#L17-L34
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Family.lean#L66-L87
[chain]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Defect.lean#L21-L25
[sweep]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L35-L45
[equations]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L58-L69
[forward]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L86-L123
[ranks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Ranks.lean#L22-L51
[defect]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Defect.lean#L52-L58
[halving]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L29-L60
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Main.lean#L15-L31
[growth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L52-L64
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Ranks.lean#L19-L25
[induction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Ranks.lean#L49-L62
