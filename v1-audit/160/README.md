# Note 160 · Can the weaker reduction change a main theorem?

**No main-theorem flaw identified in findings [47][f47], [73][f73] or [92][f92].** The strongest objection is to reusing the Lean version of Lemma 9.2. Even if its output is long enough, the quantifiers alternate strictly and each clause has at most two literals, the formal conclusion still permits output too long to print within the paper’s time bound. The main proofs have enough room in the exponent to absorb this difference.

## Two examples separating the length and time guarantees

[The paper][lemma] requires at least $n$ output bits, at most $O(T\log^2 T)$ bits and printing time $O(T\log^4 T)$. [Lean][reduction] gives a correct closed formula in time $O(T\log^k T)$ for **some** fixed $k$. [The authors][diff] flag the looser logarithmic bounds. [Finding 47][floor] already tests the missing minimum. The following direct mathematical examples test the other end of the range.

Take the language of strings starting with 1. Let $T=n+2$, a [constructible clock][clock], and set $m=T\lfloor\log_2 T\rfloor^p$ for fixed $p$ equal to 2 or 4. Use the prefix and matrix

$$
\exists a_1\ \forall b_1\ \cdots\ \exists a_m\ \forall b_m
\qquad
\left(\bigwedge_{i=1}^{m}(a_i\lor b_i)\right)\land U,
$$

where $U$ is the unit clause $a_1$ on a leading 1 and $\neg a_1$ otherwise, including the empty input. In the first case setting all the $a_i$ true wins. In the second case $a_1$ must be false, so the universal player wins by setting $b_1$ false. Every variable is used, every name is quantified once and all clauses are distinct. These are [closed formulas][qbf] even under the stricter convention about repeated names.

Give the variables consecutive names from 1 through $2m$. The [encoding bounds][size] put the length at $\Theta(m\log m)$ because at least half the names have $\Omega(\log m)$ digits and every name occurs a bounded number of times. The prefix alone exceeds $n$ bits. A multitape printer counts the input in binary, computes $m$ and makes two passes over the indices, one for the prefix and one for the clauses. Counting takes $O(T\log T)$ time. The fixed number of multiplications takes polynomial time in $\log T$. Each index update and serialization takes $O(\log T)$ steps. Printing therefore takes $O(m\log T)$ time, matching the length bound.

| Choice | Output length | Which paper guarantees fail for this witness? |
| --- | --- | --- |
| $p=2$ | $\Theta(T\log^3 T)$ | The upper length bound alone. The printing time fits. |
| $p=4$ | $\Theta(T\log^5 T)$ | Both upper bounds. [One step prints at most one bit][print]. |

Both witnesses meet the formal conclusion, with $k=3$ and $k=5$ respectively. The extra length is deliberate. The examples distinguish what the specification guarantees about **a supplied witness**. A better witness may exist, and neither example measures the authors’ printer.

## Where each objection stops

- **47 · Main lower bounds.** [The next step][slack] absorbs every fixed logarithmic power into an arbitrarily small positive increase in the polynomial exponent. [Theorem 1.3(b)][tm] uses a reduction running in time $O(n^{1+\varepsilon/4})$ and bounds its output by the printing time. For $0<\varepsilon<1/3$, composing with the hypothetical solver costs exponent $(1+\varepsilon/4)(4/3-\varepsilon)$, strictly below $4/3-\varepsilon/2$ by $\varepsilon/6+\varepsilon^2/4$. The [RAM proof][max] maximizes over every possible reduced length from zero up to the printing bound. Its [final contradiction][collapse] uses the same freedom to enlarge the exponent at each reduction. Neither proof needs a minimum output length.
- **92 · Restricted formulas.** [The paper][definition] defines QBF with an arbitrary prefix. The [restriction][remark] is a separate remark. The formal reduction uses [a block of existential choices][columns]. An answer rule required to be correct only on strictly alternating prefixes could [reverse every answer on those outputs][opposite]. The [main proof][tm] instead assumes agreement on all closed formulas, and its final line specializes to QBF itself. [Allowing repeated names][repeat] also preserves the lower bound. The [audit’s replacement proof][repair] supplies the restricted implication separately.
- **73 · Input layout.** The [introduction][intro] mentions word width alone. Both [Theorem 10.3][ram] and [its formal statement][spec] also require the input bits per cell to be computable within the stated budget. The [initial state][start] sees that value, so leaving it free could supply an answer bit. The [simulation][sim] explicitly reads its encoding and [the lower-bound proof][lower] computes it on the reduced input. The [earlier audit][layout] separates the relaxed simulation from the [QBF result][layoutqbf], which has a separate proof even without the layout computation requirements.

The [circuit depth proof][depth] and [multitape speedup][speed] precede the QBF reduction and use none of these weakened conclusions. This is a source review. The two examples above are mathematical arguments. No Lean build was run for this follow-up.

[f47]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/FINDINGS.md#L59
[f73]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/FINDINGS.md#L85
[f92]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/FINDINGS.md#L104
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/qbf.tex#L15-L17
[reduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Reduction.lean#L32-L45
[diff]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/README.md#L45-L54
[floor]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/scope-checks/README.md#L11-L32
[clock]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Sanity.lean#L26-L28
[qbf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L85-L106
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Sanity.lean#L318-L343
[print]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Timed/Defs.lean#L25-L28
[slack]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Reduction.lean#L54-L67
[tm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound.lean#L38-L52
[max]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/LowerBound.lean#L24-L36
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/qbf.tex#L7-L11
[remark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/qbf.tex#L35-L37
[columns]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Instance.lean#L54-L67
[opposite]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/note-160-strict/Scope.lean#L16-L51
[repair]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/note-160-strict/StrictBound.lean#L128-L144
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/intro.tex#L34-L44
[ram]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L22-L39
[spec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Statements.lean#L39-L54
[start]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L132-L158
[sim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Speedup.lean#L94-L108
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/LowerBound.lean#L90-L104
[layout]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/note-160-layout/Effective.md#L1-L13
[layoutqbf]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/note-160-layout/DomainBridge.lean#L124-L129
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Depth.lean#L94-L118
[speed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Speedup.lean#L37-L47
[collapse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/LowerBound.lean#L142-L172
[repeat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Sanity.lean#L311-L316
