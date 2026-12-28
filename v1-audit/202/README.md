# Note 202 · The stronger radius in the all-list proof matters

**Theorem 1.1 survives.** At the exact length cutoff for a gap of $1/9$, a linear code can pass every requested radius test through list size 1,438 and fail at 1,439. The proof only checks through 1,080, but it uses a stronger radius. That change excludes this code already at size one. A second code passes the conclusion at every size and fails the stronger test. Both have dimension three, no identically zero coordinates, and positive probability in the same distribution.

The [earlier review](../../audit-dec27/listevent202/README.md) checked the placement of the quantifiers. Here we test the mathematical implication inside the probability event.

## Three different events

Take $t$ a multiple of 120 with $t\ge1080$. Set $n=t^2$, $k=3$, $R=3/n$, $\varepsilon=120/t$ and $B=n(1-R-\varepsilon)=n-3-120t$. Let $D_h$ be the minimum total Hamming distance of $h$ distinct codewords to a common center, minimizing over both the list and the center. Write $E(C,d)$ for the event

$$
D_h>(h-1)(B+d)\qquad(2\le h\le C+1).
$$

Test only sizes for which that many words exist. This is the [formal distance convention][dist] after clearing denominators, with $h=L+1$. The [paper][long] and [Lean][formal] both use the first inclusion below. **Both inclusions are strict** for the fields constructed below.

$$
E(t,t)\ \subsetneq\ E(\infty,0)\ \subsetneq\ E(t,0).
$$

The long branch uses $\varepsilon_0=119\varepsilon/120$, adding $t$ to $B$. The mean distance at $t+1$ words then exceeds $t(B+t)/(t+1)>B$ since $t^2>B$. Average this inequality over all subsets of that size in a larger list at the same center. Each word occurs equally often, so the mean still exceeds $B$. [Lean removes the farthest word][extend] to get the same implication.

The [probability bound][general] for this single stronger event costs at most $9.16^n q^{t-\varepsilon_0 n}\le 2^{-n/15}$, since $q^\varepsilon\ge10$, $t-\varepsilon_0 n=-59\varepsilon n/60$ and $16(9.16)^{60}<10^{59}$. There is no new probability cost for the remaining sizes. The cutoff $t$ here is the one used **inside the long branch**. The other range in [the statement][main] extends to $2t$ at this length.

## A code with a first failure at a prescribed size

Put $m=4t/3$. Choose primes $p>m$ and $q>4mp$ with $q\ge10^{t/120}$. In the replay $(t,p,q)=(1080,1447,1000000007)$, so $n=1,166,400$. For a message $(x,y,z)$ use the following positions over $\mathbb F_q$.

* At $A=B+m/2$ distinct slopes $s$, output $y-sx+s^2z$.
* At the remaining $P=n-A$ positions output $z$.

Three slopes suffice for injectivity by the root bound for quadratics. Include as slopes all pair sums of distinct members of

$$
u_i=i+2m(i^2\bmod p),\qquad 0\le i<m.
$$

These sums are below $q$. Each determines $i+j$ by reduction modulo $2m$, then $i^2+j^2$ modulo $p$ and hence the unordered pair. There is room since $A-\binom m2=t^2/9-356t/3-3>0$. Fill the rest with any other distinct slopes.

For **every** $2\le h\le m$ we obtain

$$
D_h=(h-1)A-\binom h2=(h-1)\left(B+\frac{m-h}{2}\right).
$$

For the lower bound, let $b$ words lie outside a largest class of equal $z$. Each active position starts with $h-1$ disagreements if one word matches. If $a$ words match, the saving $a-1$ is at most the number of matching pairs. A pair with equal $z$ can coincide at most once. Other pairs can coincide twice, but at most $bh$ pairs involve an outsider. The repeated positions cost at least $bP\ge bh$, absorbing all the extra savings.

For equality take any $h$ of the messages $(u_i,u_i^2,0)$. Each pair coincides at exactly its own slope, with no other pair there. Choose the repeated value at each such position and a most frequent value everywhere else. This proves the exact minimum even against lists outside the construction. At $h=m$ the required strict inequality fails by equality. At $h=t+1$ the margin per unit of $L$ is still $t/6-1/2$. Thus the example also defeats preliminary improvements smaller than that amount in $B$.

### Does the random representative step catch this example?

Yes, even if the partition is chosen after seeing the entire code. The $m$ parabola points have no collinear triple, so every [first flag partition][flag] has parts of sizes $1,1,m-2$. At gain $g=\theta^2q$, its [potential][weight] multiplied over the columns is exactly

$$
(1+3g+g^2)^P(1+g)(1+g/(m-2))^{2(m-2)}.
$$

The repeated positions make all three parts agree. One slope joins the singletons. At each of $2(m-2)$ further slopes a singleton matches just one member of the large part. All other factors are one.

Write $\rho=1-B/n$ and $\tau=(\theta^4q)^\rho/(1+\theta)^2$. For both [choices of gain][gains], $\theta=1$ or $\rho/(1-\rho)$, we have $\tau<g^\rho$ and $g\ge(120/t)^2 10^{t/120}>2m^2$. The last comparison holds at 1,080 and its ratio increases with each step of 120. Dividing the product by $\tau^{2n}$ gives a lower bound of

$$
g^{m-3}/(m-2)^{2(m-2)}>1
$$

since $2P+1+2(m-2)-2\rho n=m-3$ and $2^{m-3}>m^2$. So the root exceeds the [individual partition threshold][union] at the original gap. This tests the sufficient condition in the union bound. The full tree estimate follows separately from [the paper's lower bound][gains] on bad lists.

The long branch never tests that many words. It uses the stronger gap, where two parabola words already agree at $P+1>n-B-t$ positions. The [formal bad-list test][bad] detects this pair. Its one-dimensional potential product is $(1+g)^{P+1}>\tau^n$ with the stronger parameters, since $g>1$ and now $\rho n=n-B-t$. The proof counts such exceptional codes in its failure allowance.

## A code passing the conclusion but excluded by the proof

Use $A'=B+t/2$ distinct active slopes with the same formula. Split the remaining positions as evenly as possible between copies of $x$ and copies of $z$. For $2\le h\le 2t$ we have $D_h=(h-1)A'$.

Indeed let $b$ words be outside a largest class with the same $(x,z)$. Pairs within that class never agree at active positions, so total savings are at most $2bh$. The largest frequencies of an $x$ and a $z$ sum to at most $h+(h-b)$ by counting their intersection. Thus each pair of repeated positions costs at least $b$, and there are at least $4t$ such pairs. Equality follows by fixing $(x,z)$ and varying $y$.

Now $(2t-1)A'>2tB$ since $A'<t^2$. The same subset averaging proves the conclusion for every larger list. But $D_2=A'<B+t$, so even the first test of the stronger event fails. Both codes have positive mass under the [uniform subspace law][dist].

## Reproduction and limits

[Pairs.lean](Pairs.lean) proves the lower bound for the actual quadratic evaluation formula over an arbitrary field, finite sets of messages and slopes, and any center on those slopes. It accounts for the repeated positions by adding a budget of $P$ per outlier. The common-coordinate assumptions give the two pair bounds above. The budget justification, choice of slopes, attainment and event comparisons are written proofs. See the [standalone Lean 4.34.1 check](Pairs.log). We did not rebuild the upstream project.

[The replay](profile.py) checks all 1,036,080 pair slopes, every stated minimum formula for the first example through 1,440 words, and the potential and probability comparisons. In smaller models over the field of order five, it also minimizes over all 325,500 two- and three-word lists per code, optimizing the center coordinate by coordinate. See [the log](profile.log). With Lean 4.34.1 and Mathlib available via LEAN_PATH, run

~~~sh
lean -j1 -DautoImplicit=false Pairs.lean
python3 -B profile.py | diff -u profile.log -
~~~

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/tex/intro.tex#L29-L48
[dist]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/Definitions.lean#L25-L35
[long]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/tex/parameters.tex#L5-L17
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/UpperBounds.lean#L50-L77
[general]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/Statements.lean#L59-L64
[extend]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/Decodability.lean#L17-L38
[flag]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/tex/position.tex#L7-L22
[weight]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/Potential.lean#L23-L38
[gains]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/tex/code.tex#L52-L72
[union]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/GeneralBound/UnionBound.lean#L50-L89
[bad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/GeneralBound/BadLists.lean#L19-L27
