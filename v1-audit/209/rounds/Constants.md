# From the round theorem to the OR lower bound

**The published constants work on both sides of every floor transition.** The [stated result][main] has denominator 3300. Keeping the [round theorem][round] unchanged, the same estimates and [counting errors](../README.md) give **1576**. This reflects slack in the estimate. No failure of the theorem was found.

## Checking the published proof

Let $d$ be the probabilistic degree, $\ell=\log_2(1/\varepsilon)$, $L=\log_2(2n/\ell)$ and $g=\log_2 3$. In the [last step of the round argument][end], the [loss coefficient][loss] is bounded by

$$
9\cdot256/255^2+\sqrt{18}\cdot16/225<0.34.
$$

The probability of a good round is at least $0.9$, and $e^{-0.34/0.9}>2/3$. Hence the support lower bound is at least $1.8\cdot3^{-\kappa}$.

In the [original choice of scales][original], $\kappa=\lfloor\ell/g\rfloor\ge1$ gives $\ell<(\kappa+1)g\le2\kappa g$ and $\varepsilon\le3^{-\kappa}$, including equality at powers of three. With $m=\lfloor\log_2(n/(2\ln(4/\varepsilon)))/24\rfloor$, we have $L<24m+27$ since $4\ln2\,(1+2/\ell)<8$ using $\ell\ge g>3/2$ and $\ln2<0.7$.

* For $m\ge1$ even the first value of $n$ meeting the scale threshold satisfies $2^{-24m}n\ge2\ln(4/\varepsilon)$. The atom at zero is at most $\varepsilon/4$. The [fixed polynomial][fix] thus has support mass at most $1.75\varepsilon<1.8\cdot3^{-\kappa}$. The round theorem includes equality in its degree hypothesis, forcing $d>\kappa m/20$. Since $2g<3.2$ and $L<51m$, the printed denominator $64\cdot51=3264$ follows.
* For $m\le0$ no round theorem is needed. [Uniform support][facts] gives $2^{-d}\le2.5\varepsilon$. Since $(5/2)^7<3^6$ and $\ell\ge g$, we have $d>\ell/7$. Then $L<27$ gives denominator 189.

**Where most of the slack enters.** Keep the additive 27 instead of absorbing it into $51m$. Both branches satisfy $m<40g\,d/\ell$, trivially when $m\le0$ since $d\ge1$. Counting errors gives $d\ge\ell-1$ since $(2^n\varepsilon-1)(1-2\varepsilon)\ge0$, as [derived here](../README.md). Integrality gives $d\ge1$, so $\ell\le d+1\le2d$. Thus

$$
\ell L < 960g\,d+27\ell \le (960g+54)d < 1576d.
$$

The [exact arithmetic checks](constants.py) cover both branches and use $g<317/200$. The exponential bounds use a degree-23 Taylor polynomial, a lower bound because the order-24 remainder is nonnegative for every real argument. See the [output](constants.log). The script checks numerical inequalities only. The derivation assumes the round theorem and the original fixing and uniform support bounds.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L27-L32
[fix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/or.tex#L5-L14
[facts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/facts.tex#L8-L26
[loss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L85-L92
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L5-L12
[original]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/or.tex#L16-L29
[end]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L123-L127
