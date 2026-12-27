# Note 201 · Would whole pair counts remove the exponential gap?

**No.** Once the [linear program][def] has value at least 142, requiring integer size and integer counts of unordered pairs at each distance costs **less than ten words**, at any length or distance. We also tested a stronger requirement. For every fixed $b$, insist on mutually consistent integer tables of the words seen on each choice of at most $b$ coordinates, linked to the distance counts by the paper's parity identities. The best rate still converges to the same curve. The exponential gap from real codes survives both changes.

There is one genuine limit to this repair. **At rates up to and including one half, the pointwise estimate used in the formal erasure result is impossible for integer pair counts**, even far below the curve. The distance-$N$ bin alone gives an obstruction. See also [finding 108 on the starting histogram](Sampled.md). The [paper][intro] and [Lean][stat] allow real histogram entries. Neither main theorem is refuted. These are written deductions from the cited statements, separate from the [finite-domain issue in finding 4](Review201.md).

## What a real code forces

Use the [paper's normalization][paper]. Let $A_0=1$, $M=\sum_{w=0}^N A_w$ and

$$
 K_j(w)=[z^j]\, (1+z)^{N-w}(1-z)^w,\qquad
 f_j^N(w)=K_j(w)/\binom Nj,\qquad
 B_j=M^{-1}\sum_w A_w K_j(w).
$$

Feasibility requires nonnegative $A_w,B_j$, and the positive distances below the threshold are forbidden. For an actual code of size $M$, $M A_w/2$ is the number of unordered pairs at distance $w>0$. It must be an integer. No integrality of the averages $A_w$ themselves is required.

A second test applies to the very same histogram. Let $c_T$ be the sum over all words of the signs $(-1)^{\sum_{i\in T}x_i}$ on a coordinate set $T$. The paper's [sum-of-squares calculation][paper] gives

$$
 c_\varnothing=M,\qquad |c_T|\le M,\qquad
 \sum_{|T|=j}c_T^2=M^2 B_j.
$$

For $S$ of size at most $b$, the number of words with specified bits $x$ on $S$ must be

$$
 n_S(x)=2^{-|S|}\sum_{T\subseteq S}(-1)^{\sum_{i\in T}x_i}c_T.
$$

Our stronger test asks for **one** family of integer $c_T$ meeting the square identities and bounds, with all these tables nonnegative and integral. Each table sums to $M$. Summing over any omitted bits gives exactly the corresponding smaller table. These properties follow by cancellation in the displayed formula.

The tables also give the prescribed total projected pair counts. For every $s\le b$ and $0\le r\le s$,

$$
 \sum_{|S|=s}\sum_{d(x,y)=r} n_S(x)n_S(y)
 =M\sum_w A_w\binom wr\binom{N-w}{s-r}.
$$

Indeed, sum the left side against $z^r$. Expand each factor for position $i$ as $((1+z)+(1-z)(-1)^{x_i+y_i})/2$. The coefficient of $\sum_{|T|=j}c_T^2$ in this expansion is $\binom{N-j}{s-j}(1+z)^{s-j}(1-z)^j/2^s$. Substitute the square identities. For each $w$, the sum defining $K_j(w)$ gives exactly the same expansion for a pair differing at $w$ positions, proving the formula.

## Rounding without a length-dependent loss

The key is to control **every** dual inequality with one ordering of the bins. Arrange positive weights in increasing odd order followed by increasing even order. Each row $f_j^N$ has total variation along this list at most $38/5$.

To see this, $f_j^N(w)$ is the mean product of $j$ signs sampled without replacement from $N$ signs of which $w$ are negative. It lies in $[-1,1]$. Changing two positive signs to negative affects a product only if exactly one was sampled. Hence for $0<j<N$,

$$
 f_j^N(w)-f_j^N(w+2)
 =\frac{4j(N-j)}{N(N-1)} f_{j-1}^{N-2}(w).
$$

Write $n=N-2$ and $p=\min(j-1,N-j-1)$. Taking the complementary sample preserves absolute values. By exchanging the roles of the sample and the negative positions, $f_p^n(w)$ is the coefficient of $z^w$ in $(1-z^2)^p(1+z)^{n-2p}$ divided by $\binom nw$. Replace the minus sign by plus for an absolute upper bound. Using $1/\binom nw=(n+1)\int_0^1 x^w(1-x)^{n-w}dx$ gives

$$
 \sum_{w=0}^n |f_p^n(w)|\le(n+1)I_p,\qquad
 I_p=\int_0^1(x^2+(1-x)^2)^p dx\le\frac{7}{5(p+1)}.
$$

For the last bound, substitute $t=2x-1$ and use symmetry. Integrating the derivative of $t((1+t^2)/2)^p$ gives $(2p+1)I_p=1+pI_{p-1}$ for $p\ge1$. The first three values are $1,2/3,7/15$. The bound follows by induction from $p=3$ onward.

Thus the sum of absolute two-step differences is at most $(28/5)\max(j,N-j)/N$. The join between the two lists costs at most two. For $j=0,N$ the two-step differences vanish, so the same bound on total variation works.

Now choose a positive integer unit $Q$ for the unordered counts and a smaller integer target size $m$ with $2Q\mid m(m-1)$. Multiply the entries at positive weights by $\lambda=(m-1)/(M-1)$ and keep the zeroth entry one. Each normalized dual sum $\sum A_w f_j^N(w)$ now has slack at least $1-\lambda$ by mixing with the singleton histogram.

In the specified order, round **cumulative** counts $\sum_{w\text{ in prefix}}m\lambda A_w/(2Q)$ to nearest integers, consistently at ties. Multiply successive differences by $2Q/m$ to obtain the new entries. They are nonnegative, old zeros stay zero and the last cumulative count is already integral. The new size is exactly $m$. Every prefix error in histogram units is at most $Q/m$, the final error is zero and every individual error is at most $2Q/m$.

Summation by parts now bounds the loss in each normalized dual sum by $38Q/(5m)$. Thus rounding succeeds whenever

$$
 \frac{m(M-m)}{M-1}\ge\frac{38Q}{5}.
$$

For $Q=1$ and $M\ge142$, take the largest even $m\le M-8$. Then $m\ge134$, $M-m<10$ and the left side is at least $8m/(m+7)>38/5$. Apply this to a maximizer, whose existence was checked [previously](Review201.md).

## Which part of erasure does rounding destroy?

Fix $0<\delta<1/2$ and $0<R<R^*(\delta)$. Set $m=\lfloor 2^{RN}\rfloor$. The [formal erasure estimate][erase] uses exact real size $2^{RN}$ and exponentially small relative error. We test its pointwise conclusion at the rounded size $m$, using reference $m\binom Nw/2^N$, to separate the pair issue from integrality of the size itself.

* **If $R\le1/2$**, the predicted number of ordered pairs at distance $N$ is $m^2/2^N\in(0,1]$. The actual count must be even. The relative error is at least one, including at the endpoint. This obstruction applies to every positive length.
* **If $R>1/2$**, take a fixed $R'$ strictly between $R$ and the curve. Start from [erasure at the higher rate][construction] with size $M=2^{R'N}$. Apply the preceding rounding with $Q=1$ and the specified $m$. The slack condition holds eventually. Scaling changes the relative normalization by the factor $(1-1/m)/(1-1/M)$, exponentially close to one. The last rounding error relative to the target is at most $2^{N+1}/m^2$, also exponentially small uniformly over the surviving weights. Thus the rounded estimate is attainable with integer pair counts throughout this range.

The [paper uses an approximation][average]. For a uniform random set of $m$ distinct words the exact expected positive entry is $(m-1)\binom Nw/(2^N-1)$, by conditioning on a selected word. This differs from the binomial reference by an exponentially small relative error at fixed $0<R<1$. An average need not obey the even-count restriction. The [limit proof][limit] needs only size, distance and feasibility once erasure is available.

## Why even the projection tables do not close the gap

Fix an integer $b\ge1$ and let the length grow at a fixed distance $0<\delta<1/2$. Start with an optimal histogram. Keep only its even weights. This keeps at least half the size by the last dual inequality, and preserves all the inequalities since $K_j(w)(-1)^w=K_{N-j}(w)$. Each new unnormalized dual sum is the average of two old ones.

Let $M$ now denote this retained size. Set $L=2^b$, $Q=2L^2$ and choose the greatest multiple $m$ of $2Q$ at most $M-10Q$. Eventually $m\ge40Q$, so the slack condition follows from $10Qm/(m+10Q)\ge8Q$. Round as above. This costs less than $12Q$ additional words, independent of length. By [Theorem 1.1][stat] the rounded histograms still have rate tending to the curve. Use $A,B$ henceforth for these rounded histograms and their transforms.

### All proper levels have room

Sample $W$ with probabilities $A_w/m$. We claim $W/N$ converges in probability to $1/2$. The atom at zero is $1/m$. For any fixed $a>0$, the probability of $0<W\le(1/2-a)N$ is eventually bounded by the corresponding binomial tail times $e^{\varepsilon N}$ for **every** fixed $\varepsilon>0$, by [NoExcess][excess] and its [quantifiers][near]. The binomial tail is at most $e^{-2a^2N}$ by the exponential moment bound $\cosh(t/2)^N\le e^{Nt^2/8}$ with $t=4a$. Take $\varepsilon<a^2$. This controls the expected negative deviation. The first dual inequality gives $\mathbb E W\le N/2$, so expected positive deviation is no larger. This proves the claim.

It follows that

$$
 \max_{1\le j<N}\frac{B_j}{\binom Nj}
 =\max_{1\le j<N}\mathbb E f_j^N(W)\longrightarrow0 .
$$

For detail, fix an integer $h$. For $j<h$, sampling with replacement changes the expectation by at most twice the probability of a collision, and gives $(1-2W/N)^j$. Complementation handles $N-j<h$. For the other levels, pair $h$ randomly ordered sampled positions with $h$ randomly ordered unsampled positions. Given the unordered pairs and the rest of the sample, each orientation is a fair independent choice. Any opposite signs in a pair make the conditional product average zero. When $W/N\in[0.4,0.6]$ and $N$ is large relative to $h$, each successive pair has conditional probability at most $3/4$ of equal signs. Thus the absolute expectation is at most $(3/4)^h$ plus the probability of leaving this interval. Let $h$ grow after taking the length limit.

### Integer squares and consistent tables

For each level, $U_j=m^2 B_j=\sum_w m A_w K_j(w)$ is a nonnegative integer divisible by $2Q$, including the contribution at zero. Even support gives $U_j=U_{N-j}$ and $U_0=U_N=m^2$. Set $c_\varnothing=c_{[N]}=m$ and make complementary sets have equal sums. Fill levels $1\le j\le N/2$. At the middle level of an even length, use one slot per complementary pair, dividing **both** $U_j$ and the number of slots by two.

Write $V$ for the resulting total and $H$ for the number of slots. We have $L^2\mid V$, $V/(Hm^2)=o(1)$ uniformly, and $H\ge N/2$. Put $D=m/L^2$, an integer. Decompose $V/L^2$ into at most $H$ squares of integers at most $D$.

1. Take as many copies of $D^2$ as fit. Their number is at most $L^2 V/m^2=o(H)$.
2. From the remainder repeatedly subtract the largest square that fits. At remainder $y\ge64$ the new value is at most $2\sqrt y\le y^{2/3}$. Thus $O(\log N)$ further slots suffice, since $m\le2^N$. Pad with zeros.

Multiply the roots by $L$ to get the $c_T$. All proper nonempty parity sums are multiples of $L$ bounded by $m/L$, and all square identities hold. Every projection table with $s\le b$ is integral since $2^s$ divides each summand. It is positive since the constant term $m$ dominates the other $2^s-1$ terms together. This completes the construction.

These local conditions do not assert existence of a joint table on all $N$ positions, or pairwise distance constraints inside each local table. The [code bound][gap] excludes any actual code of the constructed size for all sufficiently large lengths. No claim is made for $b$ growing with length or for the stronger linear programs that impose additional joint conditions.

## Exact replay

The [checker](paired.py) uses only Python 3.10 or later. Compare the [log](paired.log).

~~~sh
python3 -B paired.py | diff -u paired.log -
~~~

It tests 1,888 normalized rows through length 60. It certifies three fractional optima with rational primal and dual witnesses. For the upper certificates it checks nonnegative multipliers $y_j$ with $\sum_j y_j f_j^N(w)\le-1$ at every allowed positive weight, giving $M\le1+\sum_j y_j$. The rounded sizes lose less than ten in all three cases. At length 24 and minimum distance four the program has value $1048576/3$. The stronger construction gives size 348160 and passes all 2,325 tables on zero through three positions, their one-position projections, total projected distance counts and all parity-square checks. This finite example tests consistency. It does not settle existence of a code at that length. We did not replay the upstream analytic Lean build.

[PairBounds.lean](PairBounds.lean) verifies the even-count obstruction, the bound on the sequence of integrals given its recurrence and initial values, and the final rounding slack at size at least 134. These are arithmetic checks. The derivation of the recurrence, the projection construction and the asymptotic arguments are written proofs. With Lean 4.34.1 and compatible Mathlib on the search path, compare the [axiom log](PairBounds.log).

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false PairBounds.lean | diff -u PairBounds.log -
~~~

[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Definitions.lean#L16-L37
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/intro.tex#L16-L28
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/intro.tex#L49-L59
[stat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Statements.lean#L42-L54
[erase]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Statements.lean#L58-L64
[construction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Erasing/LowerBound.lean#L25-L43
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/erasing.tex#L5-L11
[limit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Main.lean#L31-L45
[excess]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Ripples/OnTheCurve.lean#L59-L75
[near]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Statements.lean#L69-L73
[gap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Main.lean#L47-L77
