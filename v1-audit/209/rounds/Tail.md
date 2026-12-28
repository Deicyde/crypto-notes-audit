# Note 209 · Capping can move the total loss in either direction

**For $\kappa\ge2$, the first degree at which the cap can increase the product of the stepwise maxima is exactly $2\kappa+1$.** This can happen with every round good in both experiments. Conversely, even at degree two the cap can strictly lower the expected log loss. The [earlier transfer](../../../audit-dec27/new209/README.md) concerns a single winning guess. The maximization in [the paper][loss] and [Lean][formal] can choose a fresh guess at every step.

## Sharp comparison before the last round

Fix a round $1\le j<m$ and its surviving polynomial $Q$ of degree at most $d\le3\kappa-1$. Assume $Q(0)\ne0$. Couple the [geometric lifetimes][law] to [Lean's lifetimes][cap] by truncating each at $m$. Let $h=m-j$, $U_b=\{i:\lambda_i\ge j+b\}$, $R_b=U_b\setminus U_{b+1}$ and $r=|R_1|$ **before** truncation. Put $a=\min(r,d)$ and $\theta=2^{-24}$. Write $G=\prod_{b\ge1} X_b$ and $\widehat G$ for its capped counterpart. Then

$$
\frac{\widehat G}{G}\le\frac{1}{s+(1-s)2^{-a}},\qquad s=2^{-\max(0,d-2\kappa)}.
$$

The [two degree tests][admit] agree here. Every derivative passes the paper's test at every step $b\ge1$, hence the union also passes Lean's test. This isolates finding 60 from finding 59.

**Before the cap.** Shift each [guess][union] down by $\kappa b$, replacing negative values by zero. This identifies identical unions, and the largest representative of a class is the easiest to admit. If $M_b$ is the largest shifted guess with nonempty union, the resulting window consists of $0\le D\le M_b$ with $D>M_b-2\kappa b$. We have $M_b\le d$, since a nonzero derivative differentiates a monomial containing its variables. For $b<h$, capping takes $M_b$ to $\min(M_b,\kappa(h-b))$. Indeed every threshold test for a derivative set keeps the same terms up to $c=h$, and the new minimum from $c>h$ is $\kappa(h-b)$ in shifted units. Every remaining union is unchanged. For $b\ge2$ every nonempty guess already passed the original window, so the maximum cannot increase at these steps.

**At the cap.** Put $A=\operatorname{supp}Q$ and write $A^U$ for expansion along $U$. At step $b$ the shifted zero union equals $A^{U_{b+1}}$. On any fiber a nonzero restriction has a nonzero highest-degree coefficient, hence a nonvanishing derivative somewhere in the union at every point. An identically zero restriction has none. Its growth ratio is therefore $\mu(A^{U_b})/\mu(A^{U_{b+1}})$. These ratios telescope. The capped final factor is $\mu(A^{U_h})/\mu(A)$ because all remaining variables die together. If $h\ge2$ the original factors from $h$ onward dominate this by the zero guesses. If $h=1$ the same argument from step two leaves only the zero-guess ratio at step one to compare.

**First step.** An extra ratio can matter only when $M_1\ge2\kappa$. Let $W$ be the original top union and $V$ the union for the extra ratio. Thus $W\subseteq V$, also in the $h=1$ comparison. Some derivative in $W$ is nonzero and differentiates at least $M_1$ variables. Its degree is at most $d-2\kappa$, so $w=\mu(W)\ge s$ by fixing all bits outside a highest-degree monomial. Write $v=\mu(V)$ and $t,c$ for the measures after expansion along the original $r$ bits. In each extra occupied fiber some derivative restricts to a nonzero polynomial of degree at most $a$ on the $r$ freed bits. Its support covers at least a $2^{-a}$ fraction of that fiber by the same monomial argument, so $v-w\ge(c-t)2^{-a}$. Since $w\le t$ and $s\le t\le c\le1$,

$$
\frac{c/v}{t/w}\le\frac{c}{t+(c-t)2^{-a}}\le\frac{1}{s+(1-s)2^{-a}}.
$$

At $j=m$ the capped loss is always zero, so an increase is impossible there as well.

## Equality and reversal on legal inputs

Take $m\ge60$, $j=m-2$, $1\le z\le\kappa-1$, $d=2\kappa+z$ and $r\ge1$. Use disjoint groups of bits. Let $Z$ be a product of $z$ bits dying at $j$, and $L$ a product of $2\kappa$ bits dying at $j+3$. Set

$$
P=\prod_{i=1}^a(1-x_i)+ZL,\qquad \lambda(x_i)=j+1\quad(1\le i\le r).
$$

When $r>d$ the last $r-d$ freed bits are unused. These inputs meet the [degree and origin hypotheses][law]. In both experiments the monomial $ZL$ has durability $2\kappa$ at $j$, wins and is [good][good]. Its score is $4\kappa+z$ and every competitor has score at most $a+\kappa$. For $r<\kappa$ **all** rounds are good. Earlier the winning monomial remains sufficiently durable and later only the small product survives.

At step one the shifted maximum drops from $2\kappa$ to $\kappa$. Every positive nonempty guess gives exactly $\{Z=1\}$ by differentiating in the $L$ variables. Its ratio is one. Only the cap admits zero, which adds the event that the first $a$ bits $x_i$ vanish. Expansion fills the cube. The later factors agree in product because all $L$ bits die together, at step three or two respectively. This gives equality above. In particular $z=r=1$ gives $4/3$.

**Reverse direction.** Take $P=1-\prod_{i=1}^d x_i$ for $2\le d<\kappa$ and $m\ge20$. All rounds are good. Condition on all bits surviving to $j<m$, with remaining lifetimes $t_i=\lambda_i-j$ and $M=\max_i t_i$. Then

$$
G/\widehat G=2^{\#\{i:h\le t_i<M\}}.
$$

Before the final death, a positive guess can differentiate **all** later variables. The union for any nonempty positive guess is exactly the event that all other variables are one. Its growth is $2^{|R_b|}$, the largest possible. At the final positive death the factor is $1/(1-2^{-d})$ in both cases. If $M=0$ both products are one. The cap merges the deaths from $h$ onward, giving the formula.

The conditional mean of $\ln G-\ln\widehat G$ is therefore

$$
d\ln(2)\sum_{t\ge h}(1-\theta)\theta^t\big[1-(1-\theta^{t+1})^{d-1}\big].
$$

For $d=2$ this is $2\ln(2)\theta^{2h+1}/(1+\theta)>0$. If any bit failed to survive, the restriction is constant and the difference vanishes. Thus the unconditional mean difference at the same round is positive too.

## Impact

**Changing representatives cannot always avoid the discrepancy.** For the increasing example, subtract two block ORs as in the [earlier forcing argument](../Forced.md). Each block has $\lfloor\kappa m/20\rfloor$ bits of lifetime zero. Two suffice since the example takes only the values $0,1,2$. Every polynomial with the same support and within this budget then restricts at $j$ to a nonzero multiple of the displayed polynomial. All losses at $j$ persist. The reverse example needs only one block to force the same restriction. The expectation above is for the original reverse example without auxiliary bits.

Neither pointwise transfer of the maximum is valid in general. [The Lean proof][average] estimates expectation directly on its capped law and uses the support inequality on that same law. The [main lower bound][main] consumes the resulting scale-mixture estimate. Neither theorem needs equality of the losses.

[The exact check](tail.py) evaluates derivatives and the original integer windows for both examples and 500 additional signed polynomials. Run `python3 -I -B tail.py` and compare [tail.log](tail.log). The general comparison and expectation calculation are written proofs.

[loss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L67-L83
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Loss.lean#L75-L81
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L5-L17
[cap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Lifetimes.lean#L19-L29
[admit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Unions.lean#L67-L77
[union]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L42-L51
[good]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L20-L34
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds.lean#L48-L77
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L57-L65
