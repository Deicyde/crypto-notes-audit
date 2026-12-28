# Note 145 · How many free bits make sorting possible with one probe?

**For one fixed valid header the exact answer is $\lceil T\log_2(W!)\rceil$ bits.** This allows the preprocessing function to depend on the entire input, including the payload. For the actual map with the header supplied as input, the most expensive header determines the answer to within one bit. Consequently the constant $\varepsilon$ in [Theorem 5.1][paper] must be **strictly below $1/1536$**. The [paper's choice][choice] and [Lean's choice][lean] are smaller.

Even **conditional on a valid header**, one probe per output can sort the whole input with probability tending to one under the uniform distribution, with a vanishing fraction of free bits. This sharpens [finding 77](../../circuit-inputs/Headers.md), where the zero-output shortcut used invalid headers. The [formal claim][goal] requires every output bit to be correct on **every** input. Its [proof][transfer] can fix a single hard header. Neither claim fails.

## Fix a header

Use the [encoded layout][layout] and [word sizes][words]. Write $m=\lfloor\log_2(n/3)\rfloor$, $\nu=2^m$. The two $m$-bit fields select $a=\log_2 L$ and $j$, both positive, with

$$
b=2^{a(15+j)}\le m/4,\quad W=2^{b+1},\quad w=128Lb,\quad T=\nu/(Ww).
$$

There are $T$ blocks of $W$ words of $w$ payload bits, [filling the payload exactly][fill]. The [free string][model] can record the $T$ stable permutations in one index among $M=(W!)^T$ possibilities. Every output bit then reads the appropriate payload bit. This uses fewer bits than [storing all keys][keys].

For the converse choose the $T$ permutations uniformly and independently. Realize each by distinct keys recording destination ranks. Fix the unused bits. In each block independently draw the payload uniformly **conditioned on its words being distinct**. With $r$ free bits the maximum probability of answering the entire output correctly is exactly

$$
\min(1,2^r/M).
$$

A string can always code one of a chosen list of permutations. We show that no fixed string's trees cover more than $1/M$ of these inputs, even before requiring the preprocessing to select this string. This avoids assuming independence between the string and the payload.

## Why looking at the payload during preprocessing does not help

Fix the string. Each tree returns a constant, a bit or its complement. Call a block local if all its output functions depend only on its own payload. Fix the local payloads. Each local output then determines at most one permutation of its block by distinctness. Each other block has at least one marked output bit that cannot read its own required payload bit, whatever the permutation.

Fix a tuple of candidate permutations. First draw the remaining payloads **without** conditioning on distinctness. In the nonlocal blocks let $D$ count positions where the tree does not read the required payload bit, counting constants as misses. Correctness imposes $D$ equations with distinct left-hand variables. Each right side is fixed or a different variable, possibly complemented. Indeed the keys and local payloads are now fixed. The equations have rank at least $D/2$. Draw one arrow per left side to its right side or to a fixed sink. One deletion per directed cycle leaves independent equations by back substitution, and cycles have length at least two. Thus the success probability is at most $2^{-D/2}$.

Here is a bound on the sum of those weights over the permutations in one nonlocal block. Mark one guaranteed miss. Discard one bit in every other word too for the purpose of counting matches, charging **only** the marked miss among the discarded bits. For each output word the remaining $w-1$ bits each prefer at most one source word where their probe could match. Give an arbitrary preference to any with none. The score for choosing a source is $2^{-u/2}$ where $u$ counts preferences against it. The sum of the products of scores over permutations is convex in each row's preference counts separately. Replacing one row at a time by an extreme point can only increase the maximum, so assume each row unanimously prefers one source.

Put $z=2^{-(w-1)/2}$. Each entry of the resulting matrix is $z+(1-z)I$ where $I$ indicates a preferred source. Expanding the products, any subset of $h$ rows forced to their preferred sources has at most $(W-h)!$ completions. Distinct preferred sources attain all these bounds simultaneously. For that choice at most $W^d$ permutations disagree in $d$ places, and none disagree in just one. Including the marked miss, the sum is at most

$$
2^{-1/2}\left(1+\frac{(Wz)^2}{1-Wz}\right)<0.8.
$$

Here $w\ge256b$ and $b\ge 2^{16}$. Conditioning on distinct words costs a factor of at most $1/(1-\binom W2 2^{-w})<1/0.9$ per nonlocal block. Since the mismatch counts add across output blocks even when probes cross blocks, the sums over permutations factor. Each nonlocal block contributes less than one, and each fixed local block contributes at most one. Dividing by $M$ and taking a union over free strings proves the result.

## Which header controls the theorem?

Set $q=\lfloor\log_2 m\rfloor-2$. The header with $a=1,j=q-15$ has $b_*=2^q$ for large $n$. Denote its permutation count by $M_*$. Integrating the logarithm above and below the factorial sum gives

$$
\frac{\log_2 M}{\nu}=\frac{1}{128L}
\left(1-\frac{\log_2 e-1}{b}+O(1/W)\right).
$$

The error in parentheses is between zero and $(\log_2 e + b+1)/(bW)$. Every other header either has $L\ge4$ or has $L=2$ and $b\le b_*/2$. Thus it loses at least a constant times $\nu/b_*$ bits in log count. There are at most $\nu^2$ headers. An index for the header and permutation tuple together, plus one option for invalid inputs, therefore needs at most $\lceil\log_2 M_*\rceil+1$ bits. The fixed-header lower bound gives $\lceil\log_2 M_*\rceil$.

In particular the minimum divided by $n$ has lower and upper limits $1/1536$ and $1/768$, since $3\nu\le n<6\nu$. At $n=6\nu-1$ the negative term of order $\nu/b_*$ absorbs even integer rounding. Thus $\lfloor n/1536\rfloor$ bits already suffice infinitely often, ruling out equality in the proposed ceiling on $\varepsilon$. The proof uses $1/(13L^{15})$ with $L\ge2$.

## What if the header is drawn uniformly from the valid ones?

Take $r=\nu/(128\cdot 2^A)$ with $1\le A\le\lfloor q/16\rfloor$. For $a\ge A$ the same factorial estimate leaves slack at least $\nu/(1024Lb)$, more than enough to include the two header fields. These headers all admit exact sorting with one probe per bit.

For $a<A$ even the best such scheme has exponentially small whole-output success on the original random keys and payloads. To check ties, put $K=2^{3b}$. Each order has probability at most $\binom{K+W-1}{W}/K^W\le e^{W^2/(2K)}/W!$ per block, by counting weakly increasing key lists. Repeat the rank estimate without conditioning, now on **all** blocks, with no marked bit and $z=2^{-w/2}$. The order probabilities and the bound hold even if the probed key bits vary for the same permutation, since the rank bound holds for each assignment of the keys. Success is at most

$$
\frac{2^r}{M}\left[e^{W^2/(2K)}\left(1+\frac{(Wz)^2}{1-Wz}\right)\right]^T
\le 2^{-\nu/(512L)}.
$$

Indeed $r\le\nu/(256L)$, $\log_2 M\ge0.99\nu/(128L)$, and the bracket costs less than one bit per block.

There are $\lfloor q/a\rfloor-15$ valid headers at each $a\le q/16$. Thus the optimal error probability conditional on validity is

$$
\frac{\sum_{1\le a<A}(\lfloor q/a\rfloor-15)}
{\sum_{1\le a\le q/16}(\lfloor q/a\rfloor-15)}
+O(2^{-\nu/(512m)}).
$$

At $A=\lfloor\log_2 q\rfloor$ this tends to zero, since the numerator is $O(q\ln\ln q)$ and the denominator is $q\ln q+O(q)$. Here $r=O(\nu/q)=o(n)$. The gap from a worst-case statement persists after excluding all invalid encodings.

## Reproduction

Run **python3 -B probe.py** and compare [the log](probe.log). The [script](probe.py) exhausts one-string strategies for one and two blocks of two words with two or three bits per word. It even allows a single probe to return any Boolean function of the orders. It checks preference sums through five rows, stable orders with ties and integer margins for the actual header parameters. Small models test the mechanisms only. The proofs are by hand, with no upstream rebuild.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/models.tex#L9-L11
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/bounds.tex#L1-L6
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets/HardLevel.lean#L97-L108
[goal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Statements.lean#L17-L20
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets.lean#L56-L79
[layout]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Definitions.lean#L116-L130
[words]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Definitions.lean#L54-L88
[fill]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Function/Parts.lean#L91-L114
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Definitions.lean#L33-L38
[keys]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Sanity.lean#L199-L209
