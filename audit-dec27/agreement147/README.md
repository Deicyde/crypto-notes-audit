# Note 147 · How much does the last one percent cost?

**Theorem 1.1 survives.** For parity of 999 bits at depth at most four, Lean verifies a nine-gate circuit with at least 99% agreement in the paper's model. A 22-gate version is right every time. Those two sizes are optimal when all gates share one orientation of the input bits, as defined below. With arbitrary signs the 99% minimum lies between **7 and 9**. The exact unrestricted minimum at depth four remains unresolved here.

| Depth at most four on 999 bits | Shared orientation | Arbitrary signs |
| --- | ---: | ---: |
| Exact parity | 22 gates necessary and sufficient | 22 suffice |
| At least 99% correct | 9 necessary and sufficient | 7 necessary, 9 suffice |
| Best agreement at 8 gates | 98.771915% | at least 98.771915% |
| Agreement attained by our 9 gates | 99.869031% | 99.869031% |

Percentages are rounded. The two numeric lower bounds on size apply to different classes. The paper allows arbitrary signs.

## Which theorem applies?

The [paper][intro] defines depth using a longest path from an input bit to the output. Theorem 1.1 assumes depth exactly $d$ and correctness for **all** inputs. The [formal statement][statements] uses the same lower limits $n\ge3$, $d\ge2$, a strict inequality, base-two logarithm rounded up **before** squaring, and a universal input quantifier. [HasDepth][defs] includes a path attaining the maximum. The [proof][use] uses that path to get $d\le s$ for $s$ gates. That step matters when passing to an upper bound on depth. See the [earlier depth comparison](../../circuit-inputs/Depth.md) and [finite cutoff test](../../v1-audit/147/README.md).

The adjacent [99% statement][statements] quantifies the size constant after fixing $d$, and measures agreement under the uniform law. It is an existence upper bound. The [paper][intro] credits the matching fixed-depth order to earlier work. The [upstream implementation][count] uses a window of counts and a concentration bound. We check the distinction by constructing the full output, including the tails, and by giving finite obstructions that use the same input law.

## Exact agreement with a shared orientation

For $n\ge2$ and positive size and depth budgets $s,d$, combine duplicate direct input wires at each threshold gate. Assume that after **one common choice** of which raw bits to complement, the raw coefficients at each gate are all nonnegative or all nonpositive. The sign can differ by gate. Weights on earlier gates are unrestricted. Complementing inputs preserves the uniform measure and takes parity to itself or its complement.

For a circuit with an output gate, discard gates off its input-to-output paths and substitute constants for input-independent gates. Group the remaining gates by longest input path. The last level contains just the output gate. A circuit returning a constant or a raw bit directly has agreement $1/2$.

Let $w_1,\ldots,w_h$ be the widths below the output and set

$$
M=2\prod_{j=1}^{h}(w_j+1).
$$

To maximize $M$, use $h=\min(s-1,d-1)$ levels and distribute $s-1$ gates as evenly as possible when $h>0$. Splitting a width $p\ge2$ into $1,p-1$ increases its factor from $p+1$ to $2p$. Moving one gate from a width at least two larger to the smaller width increases the product. With $h=0$ take $M=2$.

Write $L=\min(n,M-1)$ and let $S$ be the sum of the $L$ largest entries in Pascal row $n-1$. The best possible agreement in this class is

$$
\boxed{\frac12+\frac{S}{2^n}}.
$$

**Upper bound.** Follow a maximal chain that flips each oriented bit exactly once. Mark the edges on which any gate seen so far changes. If there were $c$ marks before a layer of width $w$, the old tuple stays fixed on at most $c+1$ runs. On each run every new gate can change at most once, since only raw inputs vary. Thus the new count is at most $c+w(c+1)$. Starting at zero and including the output gives at most $M-1$ changes, also bounded by $n$.

At rank $i$ there are $n\binom{n-1}{i}$ edges. A uniform random permutation of the bits picks a uniform edge of that rank. Write $p_i$ for the fraction crossing the output cut. Then $\sum_i p_i\le L$ and $0\le p_i\le1$. The number of cut edges is at most $nS$, by spending this budget on the largest coefficients. Equivalently, use the smallest selected coefficient as a cutoff. Every unit moved below it gains at most what it cost above it.

There are $n2^{n-1}$ edges. Every uncut edge has exactly one wrong endpoint because parity changes. Each wrong vertex can account for at most $n$ such edges. Hence at least $2^{n-1}-S$ inputs are wrong.

**Attainment.** By symmetry and unimodality choose the $L$ central consecutive gaps starting at $a=\lfloor(n-L)/2\rfloor$. For weight $k$ output the parity of

$$
a+\min\{\max(k-a,0),M-1\}.
$$

This cuts exactly those gaps. Errors occur on alternating levels strictly outside the interval, so no two wrong inputs are adjacent. Every wrong vertex therefore contributes exactly $n$ uncut edges. Both inequalities are tight.

To implement it, start with residual $k-a$. At a layer of width $w$, let $b$ be the product of the remaining radices including the final two. Test the residual against $b,2b,\ldots,wb$ in parallel. Subtract $b$ for each success by wiring its output into every later threshold. The residual in range drops to its remainder modulo $b$. Below the interval all tests fail, above it all succeed. The last gate tests residual at least one for even $a$, or at most zero for odd $a$. This uses one shared orientation and integer weights with total absolute input weight per gate at most $n+M$.

## The numerical test

For eight gates the balanced widths $3,2,2$ give $M=72$. Even all 71 heaviest gaps yield less than 99%. Nine gates give $3,3,2$ and $M=96$. The central band $452\le k\le547$ alone covers 99.762947% of inputs. Some tail weights also come out right. For exact parity, 21 gates give $M=896$, while 22 give $M=1024$.

The [independent argument for arbitrary signs](Signed.md) lets each gate choose its own orientation. It bounds agreement by $1/2+(M-1)\binom{n-1}{\lfloor n/2\rfloor}/2^n$. At six gates and depth four this is at most 94.187970%. The argument also recovers the fixed-depth exponent for a fixed advantage over half. The [six-bit test](Masks.md) shows why a common orientation matters to the chain argument. With two gates the prediction is at most three changes, yet every orientation has a chain with at least four. This challenges the proof method alone.

## Reproduction and scope

With Lean 4.34.1 and Python 3, use absolute checkout paths and the [pinned revision][intro].

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build ParityThreshold.Parity.Counting
lake env sh "$AUDIT/audit-dec27/agreement147/replay.sh" "$SOURCE"
~~~

* [Digits.lean](Digits.lean) constructs the mixed-radix circuits with the upstream gates, size, depth and weight predicates. It proves the output on every input, including both tails. [Numbers.lean](Numbers.lean) proves a finite integer inequality by kernel reduction. [Probability.lean](Probability.lean) proves that its recurrence counts subsets and derives `nine99` using the original uniform law on bit strings. This proof needs only the central band.
* [Layers.lean](Layers.lean) proves the chain accounting from the potential that counts gates at their preferred value, and the two width improvements. [Rank.lean](Rank.lean) proves the weighted cutoff and error inequalities given the incidence counts. [Signed.lean](Signed.lean) works directly with an enumerated cube under the stated local monotonicity condition. [Limits.lean](Limits.lean) checks both negative numerical comparisons in the kernel.
* The circuit-to-layer translations, selection of the central gaps, and general optimality argument above are written mathematics. The upstream existence predicate forgets signs and exact layer widths. It is the explicit construction that certifies these. [check.py](check.py) builds and evaluates the thresholds, checks 765 small truth tables, and uses exact binomial counts at all 1,000 weights for the large examples. See [the numerical results](check.log).
* The [runner](replay.sh) checks the pin, compiles the seven main files with warnings as errors and compares [40 axiom reports](expected.log) and the calculation log.
* The [separate six-bit certificate](Masks.lean) uses only Std. Follow the [single-file command](Masks.md) and compare the two entries in [Masks.log](Masks.log).

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/intro.tex#L7-L20
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Statements.lean#L15-L40
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Definitions.lean#L24-L47
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Parity.lean#L31-L54
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Parity/Counting.lean#L59-L175
