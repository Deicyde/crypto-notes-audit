# Note 204 · How much rejection does the query budget allow?

**Theorem 1.1 survives.** Both [the paper][paper] and [Lean][numbered] require rejection with probability at least one quarter. The [test predicate][test] permits any verdict on the selected positions. The separate [explicit construction][explicit] commits to independent bucket draws. We checked the quarter for that exact sampling rule, including rounding. We also found how much the choice of rule can matter.

Fix $d$ and write $h=\lceil d/3\rceil$. Replace the quarter in Theorem 1.1 by a common guarantee $r$ on all words at the required distance. Keep its other quantifiers, including arbitrarily large lengths, a constant times logarithmic redundancy, and at most $N/d$ queries on **every** draw. Then

$$
\sup r = R_d = 1-(1-1/d)^h .
$$

For each $r<R_d$ the redundancy constant may depend on $d$ and $r$. There is no claim of attainment at the endpoint. For $d=1$ the test may read the entire word and check membership, so the endpoint 1 is immediate. Below take $d\ge2$.

At $d=27$ the supremum is approximately **28.7990%**. The independent implementation on the original parameters cannot guarantee more than **28.7219%**. These are bounds for a general verdict on the queried bits and for the source's particular test, respectively. The [earlier one-parity obstruction](../../v1-audit/204/Tester.md) concerns a further restriction on the verdict.

## First check the printed algorithm

Let $B=2^K$ and $m=\lfloor B/d\rfloor$. All buckets have $N/B$ positions by [surjectivity][bucket]. Even summing sizes before removing repeated queries stays within budget. Each bucket is a parity check, so codewords pass. For a word at distance at least $d/3$, let $p$ be its single-draw rejection probability. The [source assumptions][counts] with loss $1/10$ and the [bucket identity][identity] give $10Bp\ge3d$. Since $B\ge100d$, rounding gives $100md\ge99B$. Thus $mp\ge297/1000$.

The [independent sampling formula][iid] gives failure to reject equal to $(1-p)^m$. [Quarter.lean](Quarter.lean) independently proves

$$
(2+2mp+(mp)^2)(1-p)^m\le 2 .
$$

This holds by induction on $m$. Increasing the parameter in the first factor from $mp$ to $(m+1)p$ and multiplying it by $1-p$ decreases it by $p^2+((m+1)p)^2p$. At $mp\ge297/1000$ the first factor is at least $8/3$. The probability of missing is therefore at most $3/4$, as required by the [final application][final]. This calculation uses only rational inequalities.

## Upper bound for every permitted test

Consider the uniform word of weight $h$. Its distance to the code is exactly $h$. The zero word gives the upper bound, and every other codeword has weight at least $d+1\ge2h$. A supported draw must accept the all-zero answers by perfect completeness. With $Q$ positions queried it therefore misses at least the fraction

$$
\frac{\binom{N-Q}{h}}{\binom Nh}
 = \prod_{i=0}^{h-1}\left(1-\frac{Q}{N-i}\right).
$$

For $N\ge2h$ and $Q\le N/d$ each factor is at least $1-1/d-h/(N-h)$. Replacing the factors one at a time costs at most $h^2/(N-h)$ in the product. Averaging over the draws, at least one weight-$h$ word has rejection at most $R_d+h^2/(N-h)$. The error tends to zero. This argument needs no independence between the tester's queries.

## Approaching the bound with the same type of codes

Choose an integer $s\ge 2$, set $D=4sd$ and use [Theorem 7.1][seven] at distance parameter $D$ with loss $1/s$. Choose a sufficiently large fixed $K$ with $B=2^K\ge100D$. The [construction][build] works at arbitrarily large lengths. Its bucket code is [exactly the dual of the check space][dual], has minimum distance greater than $100D$ and redundancy at most a constant times the logarithm of the length. Here $K$ and the redundancy constant are fixed before the length varies.

Use two sets of parity checks and reject if any fails. All choices are made in advance.

1. Take **one** random hash. Select $k=\lfloor(s-1)B/(sd)\rfloor$ distinct bucket labels uniformly without replacement.
2. Independently take $m'=\lfloor B/(sd)\rfloor$ independent random buckets, using fresh hashes.

The number of positions read is at most $(k+m')N/B\le N/d$. Every check accepts every codeword. Let $\Delta$ be the distance of the received word to a nearest codeword.

* **For $h\le\Delta\le D$**, the first hash puts the error positions in distinct buckets with probability at least $1-1/s$. Conditioned on that event there are at least $h$ odd buckets. The chance of missing any fixed $h$ of them is at most $(1-k/B)^h$ by the product formula. We have $k/B\ge1/d-2/(sd)$ and $2h\le d$. Thus the first part rejects with probability at least $R_d-1/s-2h/(sd)\ge R_d-2/s$.
* **For $\Delta>D$**, the lower bound on the mean number of odd buckets gives $p\ge (1-1/s)D/B$ on one independent draw. Since $m'\ge B/(2sd)$, we get $m'p\ge1$. The second part misses with probability at most $1/(1+m'p)\le1/2$. This is enough because $R_d\le h/d\le1/2$.

Letting $s$ increase proves the supremum. Using only the first part would leave a gap for distant words. The theorem bounds a mean for those words and permits many of the hashes to have few odd buckets.

## Why the particular sampler falls short

For **any** word of weight $h$, the probability of a violation on one random bucket is at most $x=h/B$, by a union bound. Put $q=1/d$ and $t=\lceil B/(2dh)\rceil$. Whenever $B\ge16hd^2$, the original independent test has miss probability at least

$$
(1-x)^m\ge(1-tx)^{2h}\ge(1-q+q^2/8)^h
\ge(1-q)^h+hq^2/16 .
$$

Indeed $m\le2ht$, $q/2\le tx\le q/2+q^2/16$, and $(1-q)^h\ge1-hq\ge1/2$. The [chosen degree][degree] in the [source call][call] gives $K\ge400d$, more than sufficient. The same comparison holds on the enlarged family above. Taking $s=128d^2$ makes its new test's worst-case rejection strictly larger than this upper bound on the independent test's rejection on **the same code**. This comparison concerns attainable guarantees. Neither named theorem requires the best possible sampler.

## Reproduction and limits

Run `sh replay.sh > fresh.log && diff -u verified.log fresh.log` here with elan, Lean 4.34.1 and Python 3. [Twenty reports](expected.log) and [the fresh replay](verified.log) check the following steps.

* [Bounds.lean](Bounds.lean) and [Sharp.lean](Sharp.lean) prove the finite product estimates, near-word bound and independent far-word bound.
* [Gap.lean](Gap.lean) proves the quantitative loss from independent draws. [Quarter.lean](Quarter.lean) checks the quarter given the source's single-bucket inequality and rounded budget.
* [check.py](check.py) counts 1,398,100 query and error subset pairs and 82,400 ordered draw cases. It also checks the arithmetic of 762 parameter choices using exact fractions. [Transcript](check.log).

These Lean checks use Std and rational probabilities. The source sampler is uniform on finite lists. For arbitrary real laws the upper bound applies to each deterministic draw before averaging. The coding arguments, interpretation of the numerical hypotheses, choice of integer parameters, averaging and limiting quantifiers are written proofs. The small examples do not instantiate the upstream codes. No new running-time or explicit redundancy bound for the modified test is claimed.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/tex/intro.tex#L7-L15
[numbered]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Statements.lean#L18-L25
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Definitions.lean#L36-L55
[explicit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Statements.lean#L30-L39
[bucket]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/Buckets.lean#L50-L57
[counts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Definitions.lean#L88-L105
[identity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/Buckets.lean#L72-L80
[iid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/ManyChecks.lean#L27-L36
[final]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/ManyChecks.lean#L64-L87
[seven]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Statements.lean#L52-L59
[build]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Main.lean#L19-L39
[dual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/Buckets.lean#L129-L157
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Heavy/RandomHash.lean#L19-L24
[call]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Main.lean#L41-L54
