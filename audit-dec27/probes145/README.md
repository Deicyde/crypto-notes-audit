# Note 145 · Do the expensive probes occur on actual queries?

**Yes.** [Theorem 5.1][paper] says that at least one tree has large depth. Some trees could correspond to free strings the preprocessing never returns. Some deep branches might never be followed. Neither possibility accounts for the lower bound.

Choose the same constants $L,c$ as in the [formal proof][choice] and let

$$
\nu=2^{\lfloor\log_2(n/3)\rfloor},\quad
A=\lceil(\log_2 n)^c\rceil,\quad
r=\left\lfloor\frac n{13L^{15}}\right\rfloor,\quad
B=\frac{\nu}{8L^{15}}.
$$

Here $\nu$ counts the output bits. Preprocessing produces a single common string for all requested indices. Query cost excludes preprocessing.

There is a constant $\delta>0$ such that for every sufficiently large $n$ a **single valid header** has the following property. Fix any family of adaptive trees, one per output position and possible $r$-bit string, with no depth limit. Draw independent uniform keys and payload. Call an output position bad for a string if the selected tree gives a wrong answer **or actually reads more than $A$ input bits** on this input, counting repeated reads. Then

$$
\Pr\{\text{some free string has at most }\delta\nu\text{ bad positions}\}
\ \le\ 2^{-2B}.
$$

The other input bits may be fixed arbitrarily or drawn independently of the keys and payload. Conditioning the keys to be distinct within each block still gives a bound of $2^{-B}$. The family is fixed before the draw. The free string may depend on everything in the input.

For an exact scheme, on all but this exceptional fraction of inputs **more than $\delta\nu$ output positions take more than $A$ probes**. This gives a distributional test of the quantifiers in [`HasProbes`][model] and [`CommonBitsBound`][goal]. It adds no defect to [finding 77](../../circuit-inputs/Headers.md).

## Why the input distribution matters

Let $m=\lfloor\log_2(n/3)\rfloor$ and $q=\lfloor\log_2 m\rfloor-2$. Let $L$ vary over the header choices for this count. For $a=\log_2 L$ the valid [header fields][layout] satisfy $a,j\ge1$ and $a(15+j)\le q$. Their number is

$$
H_n=\sum_{1\le a\le q/16}(\lfloor q/a\rfloor-15)
=q\ln q+O(q)=(\log n)^{o(1)}.
$$

Validity depends only on those two fields. The map has $\nu$ outputs, with $3\nu\le n<6\nu$. Both fields are part of the input, so all valid headers occur equally often conditional on validity.

* **Uniform valid input, exact answers.** Choose the requested output bit uniformly too. Just the one hard header gives expected cost at least $\delta(A+1)(1-2^{-2B})/H_n$. This is $(\log n)^{\Omega(1)}$. The header itself may even be announced for free, since the argument fixes it before testing the trees.
* **Uniform valid input, errors allowed.** [Probes.md](../../v1-audit/145/Probes.md) gives a one-probe scheme with $o(n)$ free bits and whole-output success tending to one. It can give up on the expensive headers. A simple version records the header and all keys when $a\ge\lfloor\log_2 q\rfloor$. This costs $2m+3\nu/(128L)$ bits there, plus a flag. The omitted valid headers have proportion $O(\ln\ln q/\ln q)$. If exactness is required, keep the same preprocessing and use a full scan on just those omitted headers.
* **Uniform raw input, exact answers.** One free validity flag suffices for expected cost $o(1)$. On invalid inputs return zero. On valid ones read all $n$ bits. The mean cost is at most $nH_n/\nu^2$. Allowing the unused positions to *encode* the sorted answer would be a different distribution.

Thus exactness can force growing mean work even when almost all valid inputs admit a cheap answer from the same scheme.

## Check against the one-probe result

The earlier fixed-header threshold $\lceil T\log_2(W!)\rceil$ counts a common string shared by the outputs, computed after the input is known. The lower bound in [Probes.md](../../v1-audit/145/Probes.md) fixes one candidate string, bounds the measure it could cover, and sums over all strings. It does not condition the payload on that string. Once keys and local payloads are fixed, the missed bits in the other blocks give equations on distinct left variables. Removing one edge from each directed cycle leaves at least half the equations independent. Local blocks determine at most one permutation each because the test distribution requires their words to be distinct. This supports the [previous one-probe proof](../../v1-audit/145/Probes.md).

The input-dependent header does not change its constant obstruction. The [actual lengths][widths] are $b=2^{a(15+j)}$, $W=2^{b+1}$ and $w=128Lb$. The [payload fills][fill] $TWw=\nu$ bits exactly. In particular

$$
T\log_2(W!)
=\frac{\nu}{128L}\left(1-\frac{\log_2 e-1}{b}+O(1/W)\right).
$$

At $n=6\nu-1$ the deficit from $\nu/256$ absorbs all rounding and the header itself. To see this without identifying the maximizing header, integrate the logarithm to get $\log_2(W!)\le W\log_2 W-(W-1)\log_2 e+\log_2 W$. Since $b\ge2^{16}$ the deficit from $\nu/(128L)$ is at least $\nu/(1024Lb)$. For $L=2$ use $b\le m/4$, and $L\ge4$ already loses a constant fraction. Thus storing the header and a fixed-width index for its stable permutations fits $\lfloor n/1536\rfloor$ bits along this subsequence. Invalid inputs can be recognized from the stored fields. Equality at $1/1536$ is excluded. The [paper's choice][epsilon] $1/(13L^{15})$ is strictly smaller.

Free access to the header reveals no key order. Free access to the keys themselves would trivially give a one-probe solution, as [Lean checks][keys]. Those are different assumptions.

## Proof on the hard header

The [choice of level][choice] fixes $L$ independently of $n$ and produces $j$ with $4b\le m$ and `Unpredictable L j (A ^ 9)`. Use the [layout projection][projection] to restrict the input. It reads back all sorted bits once, by the position formula and $TWw=\nu$. Unused positions, including the extra mask string of the separate scalar problem, can be fixed since [`sortingMap`][layout] never reads them. The number of live input bits is at most $2\nu$. Since $L$ is a fixed power of two, $B$ is eventually an integer. From $n<6\nu$ we have $r\le4B$.

**First fix any tuple of depth-at-most-$A$ trees on these live bits.** Write $p$ for the fraction on which their entire answer is right. Use $U=2^{2A}$ independent copies. The [tree simulation][trees] and its [initialization][roots] provide at most $2^E$ binary circuits such that on each tuple at least one gives the batched tree answers. The budgets are

$$
E=A(2A+1)2^A\nu,\qquad
s\le 5(A+1)\nu U\,\mathrm{lookupGates}(2A).
$$

This uses the [meaning of `HasCircGiven`][given] before the proof invokes the exact-answer hypothesis of [`Lucky.of_bets`][bet]. The fixed trees need not be correct everywhere. For large $A$, $E\le UB$ and $s+2U\nu\le A^9 U\nu$ by the [cubic lookup cost][cost] and [the same size comparison][hard]. The [paper][simulation] bets on leaf counts. Lean budgets for the rounds separately. Either overhead divided by $U\nu$ tends to zero.

The batched trees sort correctly on a fraction $p^U$. On those inputs at least one of the $2^E$ circuits must sort correctly. But copies are just [more blocks][copies], and [the circuit success bound][rare] makes each such fraction less than $2^{-U\nu/L^{15}}=2^{-8UB}$. Hence

$$
p^U < 2^{E-8UB}\le2^{-7UB},\qquad p<2^{-7B}.
$$

**Now allow arbitrary depths.** Clip each original tree after $A$ reads, answering zero on an unfinished branch. Substitute the fixed bits, keeping the live queries. If a string has at most $\delta\nu$ bad positions, the clipped answer differs from the correct one at most there. A fixed error mask can complement the designated leaf answers at no cost. Choose $0<\delta<1/2$ with binary entropy $H_2(\delta)\le1/(8L^{15})$. There are at most $2^B$ candidate masks. Indeed under independent Bernoulli-$\delta$ bits each such mask has probability at least $2^{-\nu H_2(\delta)}$.

Each fixed string and mask now gives one tuple covered by the bound on $p$. A union over $2^r$ strings and at most $2^B$ masks costs at most $2^{5B}$, proving the claimed $2^{-2B}$. This step allows preprocessing based on the full payload, with no independence assumption about the chosen string.

Within a block the collision probability of the uniform keys is at most $W^2/(2\cdot2^{3b})=2^{1-b}<1/2$. All blocks are tie-free with probability at least $2^{-T}$. Since $b\ge L^{16}$ gives $Ww\ge8L^{15}$, we have $T\le B$. Conditioning therefore costs at most a factor $2^B$ on the fixed header.

## Randomness and expected work

The numbered theorem is deterministic. For the randomized comparison, use distributions over finite query trees. The common string is the only input-dependent state the preprocessor passes to them. The probability estimate extends to random tapes independent of the input by first fixing the tapes. The selected free string may then use the input and the tapes. With separate query coins per bit, sample them for all outputs before considering which bit is requested. The estimate applies to the resulting joint draw of the input and coins. It does not promise one exceptional set that works for every possible choice of trees.

Suppose every input and requested bit receives a correct answer with probability at least $2/3$. For **deterministic preprocessing** keep the same $r$ free bits. Run an odd constant $R$ of independent queries to that bit and take their majority, with $e^{-R/18}<\delta/4$. By the binomial tail bound the amplified error is less than $\delta/4$. For **randomized preprocessing** the same reasoning applies if each run uses at most $\lfloor r/R\rfloor$ bits. Concatenate $R$ independent preprocessed strings so the full computation still fits $r$.

For uniform keys, payload, output position and coins at the hard header, the amplified query is wrong or uses more than $A$ reads with probability at least $\delta(1-2^{-2B})$. Subtract the error probability. For large lengths the mean number of reads of one original query is at least $\delta(A+1)/(2R)$. Averaging over valid headers costs the same factor $H_n$ as before. This does not treat a promise of $2/3$ success only on average over inputs as a per-input guarantee.

## Replay and scope

Run `sh replay.sh /path/to/crypto-notes` at [the pin][paper] with Elan, Lean 4.34.1 and Python 3. [The runner](replay.sh) checks the checkout and compares 12 strict [axiom reports](expected.log). [The extractor](extract.py) copies the original [decision trees, depth and evaluation][tree] into a temporary Std module. [Paths.lean.in](Paths.lean.in) proves clipping, input specialization, actual-path correctness, mask correction and the finite covering estimate for arbitrary menus. [Budget.lean](Budget.lean) proves the integer batching implication, the free-string and mask accounting, the conditioning step and the work inequality. The hard level, circuit simulation, entropy and randomization arguments are source comparisons and mathematical deductions above. The replay does not import Mathlib or rebuild the upstream correlation proof.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/models.tex#L3-L11
[epsilon]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/bounds.tex#L1-L6
[simulation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/bounds.tex#L39-L53
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Definitions.lean#L33-L38
[goal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Statements.lean#L17-L40
[layout]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Definitions.lean#L116-L130
[widths]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Definitions.lean#L54-L88
[fill]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Function/Parts.lean#L91-L114
[projection]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Function/Layout.lean#L47-L72
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets.lean#L29-L44
[hard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets/HardLevel.lean#L35-L48
[trees]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets/CommonBits.lean#L84-L116
[roots]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets/CommonBits.lean#L117-L128
[given]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets/Luck.lean#L34-L37
[bet]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets/Luck.lean#L64-L84
[copies]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets/Unpredictable.lean#L69-L84
[rare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets/Unpredictable.lean#L55-L67
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets/Tables.lean#L15-L18
[keys]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Sanity.lean#L199-L209
[tree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/DecisionTree.lean#L7-L35
