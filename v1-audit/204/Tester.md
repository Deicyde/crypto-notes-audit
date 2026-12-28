# Note 204 · Can the one-check test give the quarter guarantee?

**At $d=27$ no single parity check can do it, even with arbitrary randomness.** For every such test reading at most $N/27$ positions on the actual code, there is a word at distance nine that it rejects with probability below $0.24988$. The word can depend on the test. Two parity checks suffice within the same total budget. This answers a question about combining the two guarantees in the [introduction][intro].

Here and below all tests accept every codeword with certainty. The [formal local test][local] can give any verdict on the bits read. Its [actual implementation][implementation] rejects if **any** sampled parity fails. The [single-check theorem][single] and [strong soundness][strong] give different lower bounds. Neither promises rejection probability $1/4$ at distance $d/3$. **Theorems 1.1 and 7.2 survive.** Replacing the many verdicts by their sum modulo two would require a new analysis and sometimes cannot work.

Here is the exact minimum number of parity bits needed by a nonadaptive test for Theorem 1.1 on the codes constructed in [the proof][calls]. A draw specifies the checks and a verdict on their outputs. We count each queried position only once, even if both checks use it. The budget of $N/d$ holds for every draw.

| $d\bmod 3$ | One parity suffices through | Two are necessary starting at |
|---|---:|---:|
| 0 | 24 | 27 |
| 1 | 76 | 79 |
| 2 | 50 | 53 |

These are alternative tests using the original codes. The positive direction uses the construction's internal estimates. The theorem statement about an arbitrary local test alone would not supply them.

## Why one parity can fail

Put $h=\lceil d/3\rceil$. Every word of weight $h$ is at distance $h$ because $2h\le d+1$ and the code has minimum distance greater than $d$. For one parity bit, perfect completeness forces acceptance on result zero. Thus rejecting whenever the bit is one is already an upper bound, regardless of the verdict rule.

Fix a draw and put $w$ equal to the fraction of positions checked. For $h$ independent uniform positions the chance of an odd count in the support is $(1-(1-2w)^h)/2$. Conditional on distinctness this experiment gives the uniform weight-$h$ word. Conditioning changes the probability by at most the chance of a repetition. Averaging over the tester, for $d\ge3$ the mean rejection over those words is at most

$$
\frac{1-b_d}{2}+\frac{\binom h2}{N},
\qquad b_d=(1-2/d)^h,
$$

since $w\le1/d$. This gives the claimed worst-case obstruction for **any** sufficiently long binary linear code of the stated distance.

For the construction, let $B=2^K$, $D=100d$. By [the degree choice][degree] and [surjectivity][surj], $N\ge B\ge2^{400d}$. The repetition term is below $10^{-10}$. In each row of the table $b_d$ increases strictly. Indeed

$$
\frac{b_{d+3}}{b_d}
=\left(1+\frac6{(d+3)(d-2)}\right)^h\frac{d+1}{d+3}>1
$$

by Bernoulli's inequality and $3h\ge d$. Direct integer comparisons through 79 give $b_d<0.4999$ in the one-bit range from $d=3$, and $b_d>0.5002$ from each first failure onward. At $d=27$ the bias is $(25/27)^9$. A zero-bit test cannot reject anything by perfect completeness.

## How much error is available?

Write $u=1/B$. A [random bucket][bucket] is a parity check of size $Nu$ and includes every fixed position with probability $u$. For a word at distance $\Delta\ge h$, its violation probability $p$ satisfies

$$
p\ge (1-e)hu,\qquad e=10^{-9}.
$$

The displayed loss $1/10$ in the usual proof would be too large for the argument below. Keep the [intermediate collision bound][near] before its final rounding. The [admissible parameters][admissible] at $\gamma=1/10$ satisfy $D^3\delta\le10^{-10}$. Thus $5(D^2+1)\delta\le e$. For $\Delta\le D$, the errors of a nearest representative all occupy different buckets except with this probability, so the mean odd count is at least $(1-e)\Delta$. For $\Delta>D$ the [far estimate][far] gives at least $D/100=d$ odd buckets on average. The [bucket identity][identity] divides the mean by $B$.

## Two parity bits always suffice

Take the largest odd $m\le B/d$. Sample $m$ independent random buckets. Independently label each by a uniform member of $\{01,10,11\}$. Sum the labels of the violated buckets over the two-element field and reject a nonzero result. The two bits are just two parity checks formed before making any queries. Their union has size at most $mNu\le N/d$.

From state zero the probability of becoming nonzero is $p$. From a nonzero state the chance of returning to zero is $p/3$. The rejection probability after $m$ steps is therefore

$$
\frac34\left(1-(1-4p/3)^m\right).
$$

Since $m\ge0.99B/d$, we have $4mp/3\ge0.43$. For $0\le x\le1$, $(1-x)^m\le1/(1+mx+(mx)^2/2)$, by induction or the exponential bound. At $mx=0.43$ the denominator exceeds $3/2$. For $x>1$ the power is negative since $m$ is odd. Taking $x=4p/3$ proves rejection above $1/4$.

## Why the one-bit range is attainable

Simply summing $B/d$ buckets can waste queries where two checks cancel. Instead form a longer sum in advance and query only the remaining positions. If it would exceed the budget, replace it by the zero check.

Set $q=1/\max(3,d)$. Choose the first odd $m$ with $q_m=(1-(1-2u)^m)/2\ge q-10^{-7}$. This is the probability a fixed position survives the sum. We have $m\le B-1$, since $(1-2u)^{B-1}\le\exp(-2+2u)<1/3$. Increasing the odd length by two adds at most $2u$ to $q_m$. Thus $q_m\le1/d-5\cdot10^{-8}$.

Let $Y$ be the fraction of positions surviving the sum. For two positions $i,j$, including equal ones, let $r_{ij}$ be their probability of landing in the same bucket under the random hash. Their joint inclusion probability in one random bucket is $u r_{ij}$. Their survival indicators after $m$ draws have covariance

$$
\frac{(1-4u(1-r_{ij}))^m-(1-2u)^{2m}}4\le m u r_{ij}.
$$

This follows by multiplying the two parity signs and using $a^m-b^m\le m\max(a-b,0)$ on $[0,1]$. Averaged over all ordered pairs, $r_{ij}$ equals $u$ because every hash has equal-size fibers. Hence $\operatorname{Var}Y\le mu^2\le u$. Chebyshev bounds the probability of dropping the check by $u/(5\cdot10^{-8})^2<10^{-8}$. This uses no independence between positions.

Before dropping, rejection is $(1-(1-2p)^m)/2$. Bernoulli gives $1-2p\le(1-2u)^h+2ehu$. The same power estimate, or oddness when $1-2p<0$, bounds rejection below by

$$
\frac{1-(1-2q_m)^h}{2}-ehmu
\ \ge\ \frac{1-(1-2q)^h}{2}-h(10^{-7}+e).
$$

Throughout the one-bit range $h\le26$. The leading term exceeds $1/4+0.00005$ by the integer comparisons, and is $1/3$ for $d=1,2$. Even after dropping oversized checks the margin exceeds $1/25000$. The support can be counted before any queries by inclusion and exclusion, solving affine systems for intersections of buckets. For fixed $d$ the number of buckets used is constant in $n=\log_2 N$.

## Replay and limits

[Syndrome.lean](Syndrome.lean) verifies both recurrences, growth of the bias, the integer cutoff tests by kernel computation, the covariance bound and averaging, and both rejection estimates given their numerical premises. [Fourteen reports](Syndrome.log) use only standard Lean axioms. The sampling arguments, interpretation on codewords and connection to the source above are written deductions. No upstream rebuild was needed for these checks.

[masks.py](masks.py) uses exact fractions for sampling without replacement and directly counts sums of overlapping buckets on small spaces. [The transcript](masks.log) includes all 51 positive one-bit parameters and 14,589 finite sampling comparisons. The three large powers of two in that check are lower bounds on the construction lengths. The small spaces exercise the identities separately from the construction.

~~~sh
python3 -I -B masks.py | diff -u masks.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Syndrome.lean | diff -u Syndrome.log -
~~~

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/tex/intro.tex#L11-L16
[local]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Definitions.lean#L36-L56
[implementation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/ManyChecks.lean#L32-L53
[single]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/tex/test.tex#L34-L47
[strong]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Statements.lean#L83-L90
[calls]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Main.lean#L19-L54
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Heavy/RandomHash.lean#L19-L23
[surj]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test.lean#L142-L149
[bucket]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/Buckets.lean#L97-L110
[near]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test.lean#L73-L97
[admissible]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Construction/Constants.lean#L16-L23
[far]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test.lean#L130-L136
[identity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/Buckets.lean#L70-L79
