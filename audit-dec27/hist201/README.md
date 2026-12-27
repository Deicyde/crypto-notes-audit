# Note 201 · A typical sampled histogram really can be repaired

**The [comment above Erasure](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Statements.lean#L58-L63) is correct if “a random code” means a uniform subset with high probability and the goal is feasibility.** This qualifies [finding 108](../../v1-audit/201/Sampled.md). For every fixed rate strictly between zero and the curve, exponentially small fractional changes to a typical sample's surviving bins suffice. We can keep the size, all surviving zeros and the integrality of the unordered pair counts. At length 96 one sample in our [finite check](exact.log) needs four erased pairs replaced. The smallest possible maximum fractional change is exactly **1/628634**.

The [earlier obstruction](../../v1-audit/201/Sampled.md#a-distance-bin-that-no-sample-can-approximate) concerns a stronger demand. Asking for both tiny fractional changes to the sample and tiny relative errors against the binomial profile is impossible through rate $1/2$. Above that rate, both are attainable with high probability. The [earlier bad samples](../../v1-audit/201/Sampled.md#what-if-we-only-ask-to-restore-feasibility) still rule out a guarantee for **every** sample.

## What the theorems use

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/erasing.tex#L5-L11) introduces the binomial profile as an average. Its [Proposition 9.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/lower.tex#L5-L9) and [construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/lower.tex#L38-L45) give feasible sequences. The [Lean proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Erasing/LowerBound.lean#L24-L51) gives an existential sequence with pointwise accuracy against the [binomial reference](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Definitions.lean#L72-L76). It then discards the pointwise estimate when bounding the program from below.

The [two main theorems in the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/intro.tex#L49-L59) and [their formal statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Statements.lean#L42-L54) agree here. [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Main.lean#L38-L45) uses the lower bound. [Theorem 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Main.lean#L47-L77) uses a separate argument for actual codes. Neither theorem requires the sampling result below. The repair changes counts on paper. It need not produce any set of words realizing them.

## Sampling and the size of the repair

Fix $0<\delta<1/2$ and $0<R<R^*(\delta)$. Let $V=2^N$, $m=\lfloor 2^{RN}\rfloor$ and $P=\binom m2$. Sample a uniform $m$-element subset of the binary cube. Let $X_w$ count unordered pairs at distance $w>0$. A bin survives if $w\ge\delta N$. Under the [paper's normalization](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/intro.tex#L16-L28), a proposed list of nonnegative integer pair counts $Y$ with sum $P$ corresponds to $A_0=1$ and $A_w=2Y_w/m$ for $w>0$. Extend by zero above $N$ for [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Definitions.lean#L16-L37).

**Claim.** There is a constant $c>0$ such that for all sufficiently large $N$, with probability at least $1-e^{-cN}$ there is a feasible list $Y$ with the forbidden bins zero and
$$
 |Y_w-X_w|\le e^{-cN}X_w \qquad(w\text{ surviving}).
$$
In particular $Y_w=0$ exactly when $X_w=0$ among those bins. The fractional changes are the same in histogram units.

### A variance identity for sampling without replacement

Assign a symmetric real weight to each pair of distinct vertices of a set of size $V\ge4$. Suppose the mean over neighbors is the same $\mu$ at each vertex. Let $\sigma^2$ be the variance on one uniform pair. For a uniform sample of $m\ge2$ vertices the sum of all pair weights has variance
$$
 P\sigma^2\frac{(V-m)(V-m-1)}{(V-2)(V-3)}\le P\sigma^2.
$$
Indeed, center the weights and expose one pair in a random ordered sample. If its centered weight is $z$, a second pair sharing a slot has conditional mean $-z/(V-2)$. For disjoint slots the conditional mean is $2z/((V-2)(V-3))$. Deleting the two exposed vertices from the centered array leaves total $2z$ on ordered pairs since both row sums were zero. For each first pair there are $2(m-2)$ overlapping and $\binom{m-2}2$ disjoint pairs. Multiplying by $z$, averaging and summing gives the identity. Terms with no such slots are omitted.

For the indicator of any union of distance bins, every vertex has the same degree. Thus the variance of the count is at most its mean. In particular
$$
 \mu_w=\mathbb E X_w=P\binom Nw/(V-1).
$$

### Retain the rare bins exactly

Sort the surviving bins by increasing mean and take the longest initial segment whose means sum to at most $m/128$. Call this segment rare. It contains every bin with $\mu_w\le m/(128N)$, since there are at most $N$ bins. The central bin $p=\lfloor N/2\rfloor$ survives for large $N$ and has mean at least $P/(N+1)$.

By the variance identity and Chebyshev's inequality the total sampled count in the rare bins exceeds $m/32$ with probability at most $128/(9m)$. In every other surviving bin $X_w$ is within a fraction $m^{-1/3}$ of $\mu_w$, except with combined probability at most $128N^2m^{-1/3}$. Both bounds decay exponentially.

### Create room in all the inequalities at once

Choose a fixed $R'$ strictly between $R$ and the curve. Apply [Erasure](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Statements.lean#L58-L63) at $R'$ to obtain a feasible sequence $A'$ of size $M=2^{R'N}$. Keep the zeroth entry and multiply all positive-index entries by $\lambda=(m-1)/(M-1)$. This mixes the profile with the singleton histogram, giving size exactly $m$.

Write $K_j(w)$ for the coefficient of $t^j$ in $(1+t)^{N-w}(1-t)^w$ and $B=\binom Nj$. By the binomial theorem $|K_j(w)|\le B=K_j(0)$. For $0\le j\le N$ the normalized quantity
$$
 D_j(Y)=1+\frac{2}{mB}\sum_{w>0}Y_w K_j(w)
$$
must be nonnegative. For the real counts $T_w=m\lambda A'_w/2$ it is at least $1-\lambda$. At every surviving weight,
$$
 \frac{T_w}{\mu_w}=\frac{M}{M-1}\frac{V-1}{V}(1+\theta_w),\qquad
 |\theta_w|\le e^{-c'N}
$$
for some $c'>0$.

Round all $T_w$ down and put the missing pairs into the central bin. The resulting integer list $H$ has sum $P$ and changes each $D_j$ by at most $4N/m$, since the sum of absolute count changes is at most $2N$. Thus $D_j(H)\ge1/2$ eventually. The rare bins of $H$ total at most $m/64$ since $T_w\le2\mu_w$.

Now replace the rare bins by the exact $X_w$. Balance their net change at $p$. The count there stays positive since it started at order at least $P/(N+1)$ and loses at most $m/32$. The sum of the old and new rare counts is at most $m/16$, so the total absolute change including the central bin is at most $m/8$. All $D_j$ remain at least $1/4$.

Outside the rare bins, rounding contributes at most $128N^2/m$ in relative error against the mean. Central balancing adds at most $m(N+1)/(32P)$ there. These errors, the template error and the sample deviation are exponentially small. Dividing by $X_w/\mu_w\ge1-m^{-1/3}$ proves the claim.

### Where pointwise binomial accuracy returns

For $R>1/2$, every $\mu_w$ is at least $P/(V-1)$, exponentially large. The same variance bound gives simultaneous exponentially small relative deviations on **all** surviving bins with exponentially high probability. For example take tolerance $(P/(V-1))^{-1/3}$ and sum the failure probabilities over at most $N$ bins. The mean differs from the target $m^2\binom Nw/(2V)$ only by the factor $(1-1/m)/(1-1/V)$. Hence the same repair meets both requests at rounded size $m$.

For $R\le1/2$, the distance-$N$ bin has target $m^2/V\le1$ in ordered pairs. The sampled count is either zero or at least two. Even a real replacement cannot have relative error below $1/3$ against both values, with a zero bin required to stay zero. This is the quantifier distinction in finding 108.

## A sharp answer at the earlier counterexample's rate

Take $\delta=1/4$, $R=1/8$. In this range one can even **increase only** the surviving counts. Let $L$ count the erased unordered pairs and $S=P-L$. With exponentially high probability the least possible maximum fractional change, allowing integer pair counts and requiring size $m$, is between
$$
 L/S \quad\text{and}\quad (L+N)/S .
$$
The two bounds agree up to a factor tending to one. This part does not use the erasure theorem.

First set $g=1-h_2(1/4)$, where $h_2$ is binary entropy in bits. Then $R<g<2R$. By the binomial coefficients at the last forbidden weight (or Stirling's formula), the fraction of neighbors at forbidden distances is $2^{-gN+o(N)}$. The variance bound gives $L=2^{(2R-g)N+o(N)}$ with exponentially high probability, by taking deviations of half its mean. In particular $L$ grows exponentially and $L/m$ decays exponentially.

We need every row of the original histogram to have margin at least $4L/m$. Fix $j>0$. Apply the variance identity with weight $K_j(w)/B$. This is the average parity sign of the difference on $j$ positions. The mean over all differences, including zero, is zero. The second moment is $1/B$ by cancellation of distinct parity characters. Deleting zero leaves mean $-1/(V-1)$ and second moment at most $V/((V-1)B)$. Therefore
$$
 \mathbb E D_j(X)=1-\frac{m-1}{V-1},\qquad
 \operatorname{Var}D_j(X)\le\frac{2V}{(V-1)B}.
$$

Set $\eta=(g-R)/2$. If $B\ge2^{\eta N/2}$, Chebyshev bounds the probability that $D_j(X)<1/2$ by $O(2^{-\eta N/2})$. For smaller $B$, fix one set of $j$ coordinates and let $U$ be the sum of its parity signs on the sampled words. The [sum of squares identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/intro.tex#L20-L28) gives $D_j(X)\ge U^2/(mB)$. Each value of $U$ has probability $O(m^{-1/2})$. Indeed, the number of positive signs has masses $\binom{V/2}k\binom{V/2}{m-k}/\binom Vm$. The ratio of consecutive masses puts the maximum at the middle, where Stirling's formula gives this bound since $m/V\to0$. Thus
$$
 \Pr(D_j(X)<2^{-\eta N})\le
 \Pr(|U|<\sqrt m\,2^{-\eta N/4})=O(2^{-\eta N/4}+m^{-1/2}).
$$
Sum over $N$ rows. Row zero is automatic. With exponentially high probability all rows exceed $4L/m$ since $L/m=2^{-2\eta N+o(N)}$.

Removing $L$ pairs and adding $L$ elsewhere changes each row by at most $4L/m$. Thus **every** redistribution of the erased pairs into occupied surviving bins passes the dual test on that event. For a fractional budget $r$ the exact criterion is
$$
 \sum_{w\text{ surviving}}\lfloor r X_w\rfloor\ge L.
$$
This is necessary even if some bins may decrease, and sufficient by filling up to those capacities. It gives the two bounds since the sum of rounding losses is at most $N$. Equivalently the optimum for $L>0$ is the $L$-th smallest price $i/X_w$, counting repeats, over occupied surviving bins and $1\le i\le L$.

## Reproduction and scope

Run `sh audit-dec27/hist201/replay.sh` from the audit root with Lean 4.34.1 and CPython 3.10 or later. The [runner](replay.sh) compares [15 axiom reports](expected.log) and [exact finite results](exact.log).

* [Sample.lean](Sample.lean) uses Std. It checks the covariance arithmetic for regular distance graphs, the variance factor, the mass and dual margin after replacing rare counts, the relative error transfer, the integer capacity criterion, its bounds and the dual margin for redistributing erased pairs.
* [exact.py](exact.py) verifies the variance identity for every union of positive distances and every sample size from two through the entire cube at lengths two through four. It also checks two repairs and the optimal budget on three fixed samples at lengths 80, 88 and 96. These include an antipodal pair and a pair at distance one by design. The first repair uses a truncated binomial template whose slack is checked directly. It need not be optimal.
* The reductions to the original definitions, probability arguments, asymptotic estimates and use of the upstream erasure theorem are written proofs. We did not rebuild the analytic proof of the curve or formalize the whole sampling result.
