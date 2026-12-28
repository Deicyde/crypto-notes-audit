# Note 143 · Can the two error terms be nearly attained together?

**Yes for the decomposition theorem.** One choice of extractor realizes almost the full agreement bound simultaneously across a range of exceptional masses, even when the cells form an actual partition. The same extractor attains the coefficient of $\delta$ in Theorem 1.1 using the constant zero circuit. Every example using a nonempty exceptional set lies outside the circuit premise, by a quantitative margin.

The [paper][paper] and [Lean][goals] both test uniform agreement at $n\ge 2^{524900}$, entropy $E=n/10^9$, and gate budget $\lfloor5.23n\rfloor$. The two inputs of the [extractor test][defs] are independently uniform on the two summands. Sums are weighted by the number of representations. The [construction][transfer] obtains a decomposition and then applies [the averaging argument][average]. In particular, with bad mass $b$ the sharper upper bound before rounding is

$$
(1-b)(1/2+\delta)+b.
$$

This rechecks [finding 35](../../theorem-examples/README.md#note-143--an-even-cover-need-not-be-a-partition) and the [exceptional-prefix comparison](../../v1-audit/143/Exception.md). Requiring a partition does not remove this loss. We found no specification defect affecting the circuit guarantee.

## One extractor for all the prefix choices

Put $s=2^{-E/32}$, $\sigma=2^{-n/4}$, $m=\lceil E/64\rceil$, $a=2^{-\sqrt n}$. Fix $s\le\delta\le1/2$ and set $q=1/2-\delta+s$, so $s\le q\le1/2$. There exists one Boolean function $g$, depending on $n,\delta$, with these properties.

* Every entropy-$E$ sumset has probability of a one in $[q-s^2,q+s^2]$. In particular $g$ is an extractor with error at most $\delta$.
* Let $B$ be **any** set specified by the first $m$ bits and put $p=\Pr[B]$. Define $f_B=g$ on $B$ and zero outside. Among [circuits][gates] with at most $G=2^{\lfloor n/3\rfloor}$ gates the minimum disagreement with $f_B$ lies in $[pq-\sigma,pq+\sigma]$. Constant zero comes within $2\sigma$ of optimal.
* The agreement of $f_B$ with $g$ differs from $1-(1-p)q$ by at most $\sigma$. Thus it is within $s+\sigma$ of $(1-p)(1/2+\delta)+p$.

At $p=1$ the second bullet places the best agreement with $g$ at $1/2+\delta-s\pm\sigma$. This holds even for the original gate bound since it includes constant zero. Hence one cannot replace the coefficient of $\delta$ by a fixed smaller constant while keeping a vanishing additive term, even by strengthening the construction of the decomposition. Fix any constant $0<\delta<1/2$ and take $n$ large.

At $0<p\le a$, the decomposition below meets the published bounds. Every decomposition with the same entropy cutoff has bad mass at least $p-2s$. The relative loss is at most $4\sqrt s$, since a nonempty choice has $p\ge 2^{-m}$. Taking $\lfloor 2^m a\rfloor$ prefixes approaches the entire allowance within $2^{-m}$. Furthermore $pq\ge2^{-m}s>\sigma$, so **none** of these functions is computed by a circuit even at the much larger budget $G$. Constant zero is near optimal, never exactly optimal here. At a single point of $B$ where $g=1$, the indicator of that point uses at most $2n$ gates and improves on zero by $2^{-n}$.

## Proof of the simultaneous estimates

Choose the bits $g(x)$ independently, with probability $q$ of one. The [sample lemma][sample] uses fair bits. For the biased version only the center of the frequency estimate changes. In particular, for two lists of length $K=2^{\lceil E/6\rceil}$ whose $K^2$ pairwise sums are distinct, Hoeffding's inequality bounds the chance of deviation at least $\eta=s^2/2$ from $q$ by $2\exp(-2K^2\eta^2)$. A union over at most $2^{2nK}$ pairs of lists costs less than $1/4$, since $K\eta^2\ge2^{E/24-2}\ge n+4$. Sampling lists with replacement from a large pair of summands has collision probability at most $K^4/2^E\le16\cdot2^{-E/3}\le\eta$. Its expected frequency is the sumset mean. Apply [the same averaging step][collision] with center $q$ and deviation at most one on collisions. This gives the first bullet for all large sumsets, including those with repeated representations.

For fixed $H,B$ the expected disagreement between the circuit $H$ and $f_B$ is

$$
\Pr[\neg B,H=1]+pq+(1-2q)\Pr[B,H=1].
$$

The first and last terms are nonnegative. The $2^n$ disagreement indicators are independent, including the constant ones outside $B$. A deviation by more than $\sigma$ costs at most $2\exp(-2\cdot 2^{n/2})$. There are $2^{2^m}$ choices of $B$ and at most

$$
(G+1)(n+G+2)[16(n+G+2)^2]^G
$$

circuit descriptions. The [wire model][gates] has $n$ input bits, two constants, two earlier sources and a four-entry truth table per gate, and a single selected output. The factor $G+1$ allows any shorter length. The log of the product of the two counts is $O(n2^{n/3}+2^m)$, below $2^{n/2}$ throughout the specified range. For example the base-two log of the circuit count is at most $8nG$ there. This union costs less than $1/4$. Some $g$ satisfies both tests. Use $H=0$ for the upper bound on minimum disagreement. Use $H=0$ with the complementary event to estimate disagreement of $f_B$ and $g$.

## Partition and bad mass

Use the prefix and one further selector bit on the red side. Split the remaining bits nearly equally into free red and free blue bits, at least $2\lceil E\rceil$ per side. Fix the prefix and selector in every cell.

* Outside $B$ take the whole remaining rectangle.
* Inside $B$, for selector zero fix all free red bits and split the blue strings according to $g$. For selector one exchange the two free sides.

The one-side slices are affine subspaces. The uniform law on $v+U$ is the sum of independent uniforms on $v+U$ and $U$. The first bullet therefore makes both answer classes on each slice have at least $(s-s^2)2^{2\lceil E\rceil}\ge2^E$ elements. Each selected cell has one singleton side. Weight the cells by area and fill opposite-color coordinates with zeros. This gives uniform coverage with unique representations and bad mass $p$, half per side. The [two views][views] can each supply the header, the answer and the opposite bits, supplying the entire input on the side pinned to a singleton. Inside a selected cell one view can change nothing. Outside it, the two permissible changes act on disjoint coordinates and leave the answer zero. These are precisely the combination and hiding requirements when $p\le a$.

For **any** competing decomposition, a good cell predicts a fixed bit. Its error against $g$ is at least $q-s^2$ for either prediction. Thus

$$
(1-b)(q-s^2)\le\Pr[f_B\ne g]\le(1-p)q+\sigma.
$$

It follows that $q(p-b)\le(1-b)s^2+\sigma\le2s^2$, giving the stated bound even at $\delta=1/2$. The argument needs only even coverage and constancy on each cell, so it applies beyond partitions.

## Independent check of the circuit estimates

The stronger circuit margin in [Exception.md](../../v1-audit/143/Exception.md) also survives the recheck. Here $k=3\cdot2^{2^{18}+250}$ comes from [the selection radius][radius] and [the influence bound][moves]. Write $L=n/(2\cdot10^{13}k)$. The [transfer][transfer] gives $\sqrt n\ge10^{14}k$, hence $L\ge5\sqrt n$ and $E\ge20000L$. We checked where the estimates are weakened in [each branch][full].

1. In the [bottleneck][bottle] with $t=\lceil2E\rceil$, the two hidden counts are at least $t$ and [at least $n-12t$][complement]. Both exceed or equal $2E$. The [record count][record] costs at most $2^{1-E}$ per side for small parts.
2. The [few-fresh case][fresh] has no atypical modified inputs, and [few wires][full] uses the always-true typicality predicate. In the compression case the change of law multiplies the [saving failure][saving] by at most $2^E$. This still gives $2^Ee^{-3E}\le e^{-E}$.
3. In each random case the [unrounded exponent][luck] is $(2n/10^5)^2/(352k\cdot15n)=n/(1.32\cdot10^{13}k)\ge L+4$. The atypical and unlucky contributions are each at most $2^{-L}/16$ per side. Selecting **one** pair of regions by the sum of failures on both sides bounds each by $2^{-L}/4$.
4. The [switch list and modified view][switch] add at most $2^{1-899E}\le2^{-L}/4$ per side. [Combining the two sides][union] costs at most $2^{-L}$ overall.

The resulting circuit upper bound is $1/2+\delta+2^{-L}/2$. The simultaneous example above is a separate counting argument. It uses no assumption about attaining this last additive term, and supplies no efficient algorithm for $g$. The [application to a language in P][language] explicitly assumes a separate extractor theorem.

## Replay and limits

Run `sh replay.sh /path/to/crypto-notes` here with Git, Python 3.10+ and Elan with Lean 4.34.1. The [runner](replay.sh) checks [21 axiom reports](expected.log) and [the finite tests](expected-python.log). [extract.py](extract.py) imports the text of the pin's bit-string, combination and gate definitions into a temporary Std module. It uses Boolean XOR in place of addition in the field of two elements and predicates with membership and insertion for sets.

[Views.lean](Views.lean) checks the two views, their fibers and the combination rule. [Codes.lean](Codes.lean) encodes the inductive gate sets by lists of indexed gates, including repeated and constant sources. [Estimates.lean](Estimates.lean) verifies the integer-scaled cost and exceptional-mass inequalities and numerical margins. These check the rational versions of the estimates. The probability, counting, limit and full cut arguments above are written proofs. The Mathlib project is not rebuilt.

[check.py](check.py) tests all 16 choices of two-bit prefixes in an 11-bit model, including 4,358,144 simultaneous view changes. It checks 768 expectation identities by exhaustive enumeration and compares the larger exponent margins at four lengths. The small model tests the partition and both side counts only. It is not an extractor claim at 11 bits.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/tex/intro.tex#L5-L12
[goals]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Statements.lean#L14-L29
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Definitions.lean#L25-L67
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/FromRules.lean#L39-L57
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Decompositions.lean#L42-L65
[gates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Bits.lean#L43-L55
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/RandomExtractors.lean#L37-L65
[collision]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/RandomExtractors.lean#L100-L121
[views]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Decompositions.lean#L69-L82
[radius]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Moves/RandomPicture.lean#L64-L71
[moves]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Moves.lean#L76-L81
[full]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/FullCut.lean#L42-L100
[bottle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Kernel.lean#L19-L34
[complement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Kernel/Bottleneck.lean#L46-L51
[record]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Conversation.lean#L67-L89
[fresh]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Gates/Fresh.lean#L41-L52
[saving]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Gates/Saving.lean#L155-L169
[luck]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Gates/Luck.lean#L26-L59
[switch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Gates/ReadOnce.lean#L144-L175
[union]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Decompositions.lean#L138-L149
[language]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Statements.lean#L52-L72
