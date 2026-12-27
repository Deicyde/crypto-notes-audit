# Note 202 · When the gap is smaller than one symbol

**The length cutoff matters.** At rate $1/2$, take any even block length $n\ge 10$ and gap $\varepsilon=1/n^2$. There exists a code of exactly that rate with at most $2n$ codewords in every allowed ball and only $2n$ bits per symbol. Both costs divided by $1/\varepsilon$ tend to zero. This tests the scope of the optimality claim for ordinary list decoding.

The [paper's discussion after Corollary 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/tex/intro.tex#L55-L65) compares the achieved list size and bit count with lower bounds for long codes. In [ListsMustBeLong and SymbolsMustBeLong](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/Statements.lean#L87-L95) the gap is fixed **before** the threshold for the block length. In the second result the exponent limiting list growth can also depend on the gap. The lower bounds would give $n^2/2-1$ and $n^2/4-1/2$ if one applied their numerical conclusions along this sequence without those qualifications. Both exceed $2n$.

**No numbered theorem is contradicted.** The example uses general codes, as allowed by [CodeExists](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/Definitions.lean#L36-L41). The [random linear code upper bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/Statements.lean#L33-L49) has its own length conditions. In particular the bound in `BothAtOnce` asks for $n\ge 240/\varepsilon^2$. The example is outside that range. It makes no assertion about average radius, efficient decoding or linearity.

## How rounding changes the answer

Write $n=2k$ and $0<\varepsilon<1/2$. By the [inclusive distance convention](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/tex/intro.tex#L29-L35), the largest allowed integer distance is

$$
d=\lfloor n(1/2-\varepsilon)\rfloor=k-h,\qquad h=\lceil\varepsilon n\rceil.
$$

Every gap in $(0,1/n]$ gives exactly the same balls. In particular $1/n^2$ and $1/n$ both give radius $k-1$.

## Counting without replacement

Let $b=\lceil 2n/h\rceil$, $q=2^b$, $M=q^k$, $N=q^n$, $a=2^n$ and $t=b+1$. Select a uniformly random **ordered** list of $M$ distinct words from the $N$ possible words. Its image has rate exactly $1/2$. Write $(x)_t=x(x-1)\cdots(x-t+1)$. Here $t\le 2^b\le M\le N$.

A fixed ball contains at most $B=2^n q^d$ words. Choose the positions that differ from its center in at most $2^n$ ways, then fill at most $d$ positions. For a specified ordered tuple of $t$ distinct messages, the probability that all land in that ball is at most $(B)_t/(N)_t$. This uses the uniform marginal on ordered distinct words, so collisions require no separate estimate.

Union over all centers and all ordered tuples. The probability of any list longer than $b$ is bounded by

$$
N(M)_t\frac{(B)_t}{(N)_t}
 \le N\left(\frac{MB}{N}\right)^t
 \le \frac{N}{a^t}=2^{-n}.
$$

The first inequality uses $(B-j)N\le(N-j)B$ until the numerator vanishes. The second follows from $q^h\ge 2^{2n}$, so $aMB\le N$. Finally $N=a^b$. Some code therefore achieves list size and bit count at most $b$ together. Setting $h=1$ proves the example.

## A matching scale for shrinking gaps

For even lengths tending to infinity, $\varepsilon\to0$ and lists of size $L=2^{o(n)}$, the order of both costs for general codes of rate at least $1/2$ is $n/h$, equivalently $\min(n,1/\varepsilon)$. Here is a lower bound to accompany the finite construction.

* **Bits.** Average the number of codewords in a ball over all centers, counting even just the distance-$d$ shell. This gives $L\ge \binom{n}{d}(1-1/q)^d/q^h$. Since $h=o(n)$, we have $\binom{n}{d}\ge \binom{2d}{d}\ge 2^{2d}/(2d+1)$. Using $1-1/q\ge1/2$ first shows $h\log_2 q\ge n/2-o(n)$, hence $q\to\infty$. Substituting back gives $h\log_2 q\ge n-o(n)$.
* **Lists.** Fix $k-1$ coordinates. At least $q$ words agree on them by pigeonholing. Among those words take $s=\min(q,\lfloor(k+1)/(h+1)\rfloor)$. Build one center agreeing on the fixed coordinates, then copy $h+1$ more positions from each chosen word using disjoint sets of positions. Each word agrees in at least $k+h$ positions, so $L\ge s$. The bit bound makes $q$ larger than $(k+1)/(h+1)$ eventually. This gives $L=\Omega(n/h)$.

For $n\varepsilon\ge1$ the scale returns to $1/\varepsilon$. The distinction therefore disappears in the length range used to establish the upper bound in the paper.

## Reproduction

Run `sh audit-dec27/rounding202/replay.sh` from the audit root with Lean 4.34.1 through elan. [Counting.lean](Counting.lean) is independent of the upstream build and imports only Std. The [nine reports](expected.log) cover the ordered-tuple inequality with denominators cleared, the two parameter substitutions, strictness of the counting estimate, the integer radius and the two numerical comparisons. The interpretation as a probability, the ball counts, the existence argument and the matching asymptotic lower bounds are written arguments. The check does not construct a code or reprove the upstream theorems.
