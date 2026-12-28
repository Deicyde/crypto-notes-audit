# Note 209 · How much does fixing one polynomial really cost?

**The factor 1.5 in [Lemma 6.1][paper] is the sharp uniform constant as the input length and distribution vary, even at the true minimum degree and error $1/3$.** The [actual application][use] has extra room. On its scale mixture the fixed polynomial can have support probability at most $13\varepsilon/8$, improving $7\varepsilon/4$. No flaw in [Theorem 1.2][main] follows. We also give a weaker, independent lower bound that avoids the round definitions in findings 59 and 60.

## The exact price

Fix $n\ge1$ and work over the reals. Among polynomials $Q$ of degree at most $d$ with $Q(0)=1$, let $b(n,d)$ be the smallest possible worst-case probability of $Q(x)\ne0$ for $x\ne0$ when $Q$ is randomized. There are finitely many support patterns. By finite minimax, $b$ is also the largest, over input distributions off the origin, of the minimum support probability of **any single** such $Q$. Normalizing at zero leaves the [support][support] unchanged.

The smallest worst-case error of a random degree-$d$ polynomial for OR is exactly $e=b/(1+b)$.

* [Condition on correctness at zero][condition] and put $Q=1-P$. This gives $b\le e/(1-e)$.
* Conversely, use the constant one with probability $b/(1+b)$ and $1-Q$ otherwise, taking an optimal law for $Q$. Each input has error at most $b/(1+b)$.

On three bits $b(3,1)=5/11$, so the optimal error is $5/16$. Give weight two to each singleton and the full input and one to each pair. Of the eleven units, a linear form without constant term can equal one on at most six. The [check](fixing.py) solves all 29 independent triples of hit equations. Any consistent hit set has a basis extendible to three independent equations by adding singleton equations. Choosing a subset with those same weights and summing its bits attains six hits out of eleven at every nonzero input. Thus the ratio $16/11$ is forced at a legal error and the true minimum degree.

For each $d\ge1$ let $n$ be the last length with $b(n,d)\le1/2$. Such a length exists by the independent argument below, and $n\ge d+1$ by the [single-error construction](README.md). The minimum degree at error $1/3$ is exactly $d$ there. Otherwise the extra variable could be included by $P+x_{n+1}(1-P)$ within degree $d$. Ignoring one uniformly random bit in a test for $n+1$ bits only loses the input when that bit is the unique one. Hence

$$
\frac12<b(n+1,d)\le b(n,d)+\frac{1-b(n,d)}{n+1},
\qquad b(n,d)>\frac12-\frac1{2n}.
$$

For the maximizing input distribution every eligible fixed polynomial therefore costs more than $(1.5-1.5/n)\varepsilon$ at $\varepsilon=1/3$. This proves sharpness as $d$ grows. It does not identify that distribution with the scale mixture.

## What the main proof needs

Let $u$ be the probability of the origin. Keeping the two cases separate in [the averaging step][condition] gives a support bound

$$
u+(1-u)\frac{\varepsilon}{1-\varepsilon}
\le \varepsilon\frac{5-2\varepsilon}{4(1-\varepsilon)}
\le\frac{13}8\varepsilon.
$$

The first inequality uses $u\le\varepsilon/4$ in the [many-scale case][use]. The second uses $\varepsilon\le1/3$. In fact $u<\varepsilon/4$ there since $(1-p)^n<e^{-np}$ for every sampled rate and $n>0$. This is strictly below the [required $1.8/3^\kappa$][single] when $\varepsilon\le3^{-\kappa}$. The estimate works over every characteristic-zero field using the same [support transfer][transfer].

## An independent check on the actual scale mixture

This argument gives **unbounded degree**, quantitatively $\Omega(\log\log n)$ at constant error. It uses neither the claimed logarithmic lower bound nor the two round definitions. It falls short of the full logarithmic rate.

**First take fair bits.** A real multilinear polynomial of degree $t\ge1$ with $r\ge1$ disjoint monomials of degree $t$ vanishes with probability at most $2r^{-1/(2\cdot8^{t-1})}$. For $t=1$, complement variables to make the nonzero coefficients positive. Solutions form an antichain, with probability at most $\binom r{\lfloor r/2\rfloor}2^{-r}\le1/\sqrt{r+1}$ by counting maximal chains and the central binomial bound. The latter follows by induction at even sizes using $(2a+1)(2a+3)\le(2a+2)^2$, then at odd sizes by comparison to the next even size.

For $t>1$ put one variable from each matched monomial in $X$, all the rest in $Y$. The square of the zero probability is at most the probability that $P(X,Y)-P(X',Y)=0$ for an independent copy $X'$, by conditioning on $Y$. This difference has degree at most $t-1$ in $Y$. The $r$ disjoint residual monomials have coefficients linear in $X-X'$, each involving its own distinguished variable.

With probability at most $2r^{-1/4}$ fewer than $r^{1/4}$ of those coefficients are nonzero. Indeed, sample $k=\lfloor\sqrt r\rfloor$ coefficients without replacement. For any fixed sample a linear combination can retain all $k$ distinguished variables, by avoiding finitely many proper hyperplanes. Conditioning on $X'$ and the unsampled bits, the probability all sampled coefficients vanish is at most $1/\sqrt{k+1}$. If fewer than $r^{1/4}$ survive, the probability of sampling any survivor is at most $kr^{1/4}/r$. Adding gives the claim. On the remaining event apply induction to the difference. The squared probability is at most $2r^{-1/4}+2r^{-1/(8\cdot8^{t-2})}$, giving the asserted exponent.

**Now take [the actual rates][rates]** $p_j=2^{-24j-1}$ for $1\le j\le m$. Take $d,m\ge1$. For an integer $g\ge4$, put $B=g\cdot2^{3d-2}$, $A=2^B$, $K=2B$ and $L=d2^g$. For every normalized multilinear $Q$ of degree at most $d$,

$$
\Pr_{\nu_m}[Q=0]\le4\cdot2^{-g}+\frac{d\lceil B/12\rceil}{m}.
$$

For each present positive degree $t$, let $q_t$ be the inclusion rate at which a random subset contains the variables of at least one degree-$t$ term with probability $1/2$. This exists by continuity. At most $\lceil B/12\rceil$ rates per degree lie strictly between $q_t/L$ and $AKq_t$, since $\log_2(AKL)\le2B$. Indeed $\log_2(KL)\le B$ at $d=1$ by $4g\le2^g$, and each increment of $d$ adds at most four to the left while multiplying the right by eight.

Outside those exceptional rates, fix $p=p_j$.

* Where $p\le q_t/L$, omit the degree-$t$ terms. Their probability of affecting the value is at most $1/L$. The union of $L$ independent rate-$p$ sets has rate at most $q_t$, so the chance none of the $L$ sets contains such a term is at least $1/2$. The total cost of all omissions is at most $2^{-g}$.
* If nothing but the constant remains it is one. Otherwise take the highest remaining degree $t$, so $p\ge AKq_t$. Retain each variable with probability $2p$, assigning retained variables independently to $A$ groups uniformly. Set unretained bits to zero and use fair bits on retained positions. A given group has rate $2p/A\ge Kq_t$, so it contains a degree-$t$ term except with probability at most $2^{-K}$ by comparison with the union of $K$ independent rate-$q_t$ sets. All groups succeed except with probability at most $A2^{-K}\le2^{-g}$. Their terms are disjoint. Setting the other coordinates to zero only deletes terms, so all these leading coefficients survive. The fair-bit bound now gives zero probability at most $2^{1-g}$ on successful restrictions.

Averaging proves the estimate. For fixed $d$ the support probability tends uniformly to one by taking $g$ large and then $m$ large. At $g=4$ and $m\ge5d\lceil8^d/12\rceil$, support is at least $11/20$, exceeding $13/24$ by $1/120$. The [actual choice of $m$][choice] grows proportionally to $\log n$ at error $1/3$, so a successful degree must obey $m<5d\lceil8^d/12\rceil\le5\cdot16^d$. This gives the stated weaker rate.

[Python](fixing.py) checks the three-bit game and the [finite arithmetic](fixing.log). Run `python3 -I -B fixing.py | diff -u fixing.log -`. The general arguments are written proofs.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/or.tex#L5-L14
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L27-L30
[condition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L20-L40
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L44-L65
[support]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Facts.lean#L141-L143
[single]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Statements.lean#L78-L82
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Facts.lean#L170-L185
[rates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Definitions.lean#L67-L76
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L110-L131
