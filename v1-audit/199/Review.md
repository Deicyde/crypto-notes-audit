# Note 199 · Does a team of high influence guarantee progress?

**On an actual intermediate pair in the proof of Theorem 1.1, a team of influence $1/4$ can make progress of only $1/64$.** The proof needs at least $1/32$ there. This tests the passage from the [influence theorem][influence] to the [one-round bound][main]. Both [the paper][finish] and [Lean][recruit] explicitly use the stronger [two-set theorem][two]. The example explains why. We found no gap in the main conclusion.

We also checked the dependence on the error parameter. Tracking the mean of an indicator throughout the walk gives a bound on the uniform Boolean cube valid for all $n\ge2$ and $0<\eta<1/2$.

$$
|Q|\le \frac{2{,}500{,}000}{\eta^2}\frac{n}{\log_2^2 n}.
$$

The conclusion is the same as the [formal statement][statement]. This implies the published bound since $2{,}500{,}000\eta^2<10^6$. For instance, at $\eta=(\log_2 n)^{-3/4}$ the printed bound eventually exceeds $n$, while this one is $o(n)$. The deduction uses the paper's spectral and coupling arguments. It concerns the uniform-bit theorem only.

## A reachable intermediate pair

Write $D_Q$ for the inputs whose entire $Q$-fiber lies in $D$. For a Boolean function the two residual sets are the all-one and all-zero fibers. Put $a,b$ equal to their probabilities. Success means $\min(a,b)\le\eta$. Enlarging $Q$ by $T$ replaces each residual set $D$ by $D_T$, since $(D_Q)_T=D_{Q\cup T}$. The drop in $a+b$ counts exits from the two residual sets. Influence of the indicator of one set also counts entries from points outside both.

Take $n=2^{32768}$, $\eta=1/4$ and $\theta=\eta^2/2=1/32$. Use only seven bits, a selector of two bits, a block $T$ of four bits and one bit $z$. Ignore all other coordinates. The paper's $K=(\eta^2\ln n/448)^2$ exceeds seven, so the team case applies at both steps. Its size limit is $\sqrt n$. The printed final size limit is below $n$.

| Selector | Output |
| --- | --- |
| 00 | 1 |
| 01 | 1 if $T$ is all zero, otherwise $z$ |
| 10 or 11 | 0 |

Initially the one-set has mass $49/128$. Choosing just $z$ lowers the sum by $15/64$, exceeding $1/4-\theta$. This is a legal first witness even for Theorem 8.1. The remaining sets are $A$ of mass $17/64$ and $B$ of mass $1/2$. Both exceed $\eta$.

On every fiber with selector 01 the indicator of $A$ varies with $T$. Its team influence is $1/4$, at least $\operatorname{Var}(1_A)-\theta$ as required by Theorem 2.1. Yet the only exits come from selector 01 with all four bits zero. Their mass is $1/64$. Theorem 8.1 requires $ab-\theta=13/128$. For comparison, changing the first selector bit permits exits from all of $A$ and satisfies the stronger requirement. This distinguishes the two guarantees for individual witnesses. It does not exclude a different deduction using Theorem 2.1.

## Rechecking the walk at small probabilities

Set $r=(\ln n)/32$. If $\eta r\le2$, taking every coordinate already fits $1152n/(\eta^2r^2)$. Otherwise $r>4$. At each unfinished state name the larger residual set $A$ and the smaller $B$. Thus $a\ge b>\eta$. Use

$$
\theta=ab,\qquad \delta=\theta^2/(64b),\qquad K=r^2\delta.
$$

We claim that if $I(A)\le K$ a team of at most $n/r^2$ coordinates lowers $a+b$ by at least $ab/2$. Two changes to the published lemmas need proof.

**1. The cutoff $K$ can be below one.** In [Proposition 8.3][predict] put $d=K/\delta=r^2$. We have $0<\delta\le1/64$. The [tuple estimate][tuples] depends directly on $I(A)$, so the three Markov bounds each cost at most $\delta$ for this $K$. The power of two $j$ still satisfies $r\le j<2r$. The [remaining exception][prediction] costs at most $e^{-jr}\le e^{-r^2}\le \delta$, since $\delta\ge\eta^3/64>1/(8r^3)$ and $e^{r^2}\ge r^8/24\ge8r^3$. This replaces the source's use of $K\ge1$. The resulting predictable list has length at most $m=r^2e^{20r}$ and misses at most $k=2r$ entries except on spectral mass at most $4\delta$.

**2. The allowed exceptional mass changes.** Start with $g=1_B$. At every step of the [composed walk][walk], the current $g$ stays in $[0,1]$ with mean $b$, by [stationarity][stationary]. Hence its variance is at most both $b$ and $1/4$. Use the paper's sign $f=2\cdot1_A-1$. The opposite sign in Lean has no effect on absolute covariance.

In the [four-term truncation][truncate] the discarded spectral part has squared norm at most $4\delta$. Its contribution to the covariance is at most $\sqrt{4\delta b}=\theta/4$ by Cauchy–Schwarz and the bound on the variance of $g$. This is the one term where we change the variance estimate. The small-increment contribution is at most $\theta/4$ using $\kappa=\theta/(4K)$. The overflow contribution is at most $\theta/4$ by the unchanged conditional variance bound $1/4$ and cutoff $4/\theta^2$. If absolute covariance is at least $\theta$, the surviving term has magnitude at least $\theta/4$. Its square is at most one quarter of the surviving mass, so that mass is at least $\theta^2/4$ as before.

The [flow and coupling steps][flow] now apply unchanged. In the [Lean proof][step] the lower bound on $K$ supplies positivity, and the prediction hypothesis is used to get the targets just rechecked. Each step costs $m+1$ on either side and drops the squared norm by at least

$$
\Delta=\frac{\theta^6}{2048\cdot 9^{2r}K^2}.
$$

The initial squared norm is $b$. Thus at most $b/\Delta$ steps are possible. Once absolute covariance is below $\theta$, the joint mass from $A$ to $B$ exceeds $ab-\theta/2=ab/2$. By [the two endpoint argument][endpoints], this gives a team with the required drop and size at most

$$
\frac{2b(m+1)}{\Delta}
=9^{2r}r^4(m+1)/(a^2b^3)
\le 9^{2r}r^9(m+1)\le e^{30r}\le n/r^2 .
$$

Indeed $a,b>2/r$, $9^{2r}\le e^{5r}$, $m+1\le2r^2e^{20r}$ and $2r^{11}\le e^{5r}$. The last estimate follows from $\ln r\le3r/8$ for $r\ge4$ by the tangent at four.

## Paying for every coordinate

Let $s=a+b$ and use the potential $1/(s+\eta)$. If the new sum is $u\le s$, the increase is at least $4(s-u)/(9s^2)$ since $s>2\eta$. Charge each additional coordinate $r^2\eta/(1152n)$.

* If $I(A)>K$, one coordinate reduces $a$ by at least $K/(2n)$ by the [single-coordinate identity][single]. This is $r^2a^2b/(128n)\ge r^2s^2\eta/(512n)$. The increase pays its charge.
* Otherwise the team reduces the sum by at least $ab/2\ge s\eta/4$. The increase is at least $\eta/(9s)\ge\eta/9$, enough to pay for $n/r^2$ coordinates.

Each step strictly reduces the sum, so it adds at least one coordinate and the process terminates. The potential never exceeds $1/\eta$. Summing the charges gives $|Q|\le1152n/(\eta^2r^2)$. Substitution and $\ln 2>0.69$ give the claimed constant.

## Verification boundary

[Budget.lean](Budget.lean) checks the truncation arithmetic, walk cost identity as an inequality, both potential estimates and the sum of charges. [The finite replay](fibers.py) verifies the seven-bit witness and exhausts all three-bit truth tables and initial faces, including 16,384 successive face checks and 604,160 spectral subfamilies after coordinate resampling. It also checks a six-bit term for which the mean bound pays the truncation budget and the uniform variance bound alone falls short. This last test concerns the inequality for a term, without asserting the predictor discards it.

The predictor adaptation, walk and exponential estimates, and identification with the source are written arguments. We used cached Mathlib dependencies and did not rebuild Note 199. Run from this directory with those dependencies on LEAN_PATH and compare the [Lean](Budget.log) and [Python](fibers.log) transcripts.

    lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Budget.lean
    python3 -I -B fibers.py

[influence]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/teams.tex#L11-L16
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/intro.tex#L15-L21
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Statements.lean#L16-L21
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/coalitions.tex#L173-L182
[recruit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/OneRound.lean#L35-L76
[two]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/coalitions.tex#L3-L10
[predict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/coalitions.tex#L19-L34
[tuples]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/spectral.tex#L9-L14
[prediction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Teams/Prediction.lean#L109-L156
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/coalitions.tex#L164-L171
[stationary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Teams/Couplings.lean#L102-L118
[truncate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/coalitions.tex#L109-L124
[flow]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/coalitions.tex#L126-L157
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Teams/Step.lean#L120-L155
[endpoints]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/coalitions.tex#L66-L91
[single]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/OneRound.lean#L20-L33
