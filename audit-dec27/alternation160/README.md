# Note 160 · Does the strict conversion fit the paper’s bit budget?

**Yes, before the extra padding for a thin varying part.** The [v1 examples](../../v1-audit/160/README.md) show what the loose formal statement permits. Here the object measured is the particular table recipe in the source. With the choices displayed in its proof, both the original table and the audit’s width-three, strictly alternating version have $\Theta(T\log^2 T)$ bits, at least $n$ bits, and admit a deterministic multitape printer running in $O(T\log^3 T)$. This meets [Lemma 9.2][paper]. The later sparse construction spends at least another logarithmic factor on that table.

This agrees with the [recheck of finding 92](../../v1-audit/160/Review.md). [Theorem 1.3(b)][main] concerns unrestricted QBF. The [extra remark][remark] allows strict alternation and width at most three. The last [raw column][prefix] is entirely existential and contains adjacent binders. Restricting the solver to alternating prefixes therefore breaks that direct application. The audit’s [conversion][emit] resolves the shape issue. The question here is whether meeting the restrictions costs the more precise bounds omitted from the [Lean statement][reduction].

## What gets counted

Fix a machine for $Y\in\mathrm{ATIME}(T)$ and take $T=T(n)\ge n+2$ with the [binary clock][clock]. Use the [time allowance][reduction] $r=(c+1)(T+1)$ for its fixed constant $c$. Set $d=\lfloor\log_2 r\rfloor+1$, $L=d+1$ and $N=(r+1)(L+2)$. The [referee][rules] has $N$ rows. Take the [displayed finite alphabet][alphabet] of cardinality $A\ge1$ for the bit indices of one column. This is the fixed product of the four entry types. Each row has $4A$ bits across all columns.

* In [each local rule][local], there are two loop bounds. In source order the pairs are $(1,1),(1,r),(1,r),(L,1),(1,r),(L,r),(1,r),(1,1)$. Their products sum to **$N+2r$** triples, at most $3N$. A single output piece $k$ sees at most $2L+6$ triples. Charging that maximum to every piece would lose a logarithm.
* [For each triple][forbid], the displayed filter lists at most $E=2^q$ forbidden patterns, with $q=12A$. Each produces one clause of exactly $q$ literal occurrences, even when two row indices coincide. Thus the raw clause count $C$ is at most $3EN$. The [four columns][prefix] bind $4AN$ variables, including slots that never occur in the matrix.
* The [chain][chain] for each clause introduces $q+1$ variables and outputs $q$ triples of literals and two units. [Alternation][alternate] replaces each binder, including the new ones, by a universal–existential pair. This doubling is relative to the **expanded** prefix. Counting one item per binder, literal occurrence and clause gives
  $$
  2(4AN+(q+1)C)+(3q+2)C+(q+2)C\le HN,\qquad H=8A+18(q+1)E .
  $$
  This bound covers the raw count too.

## Names, bits and the lower floor

The [original name][names] for slot $b$ on row $j$ is $v=4Aj+b$ with $0\le b<4A$. The new pair for it has names $4v,4v+1$. An [auxiliary slot][rename] $i$ of piece $k<N$ gets names $4(Ni+k)+2,4(Ni+k)+3$. Here $i<(q+1)E(2L+6)$, since the auxiliary index restarts in each piece. Thus all names are below
$$
P(r+1)d^2,\qquad P=64A+160(q+1)E,
$$
using $N\le4(r+1)d$ and $2L+6\le10d$. For $a=\lfloor\log_2 P\rfloor+1$ this takes at most $a+3d$ binary digits, since $r+1\le2^d$ and $d\le2^d$. The [bit-length comparison][size] charges at most ten times the sum of the name digits and clause count, plus three. Hence a common upper bound on the bit length $m$ is
$$
B=(40(a+3)H+3)(r+1)d^2.
$$

Conversely, even **one fixed slot per row** has name at least $j$ on row $j$ in both prefixes. The rows $j\ge r$ contribute at least $(N-r)d\ge rd^2$ digits. The same comparison gives $m\ge rd^2\ge n$, also on the smallest inputs. All constants can depend on the machine. The bound says little about practical feasibility.

## A printer for these formulas

The [original][alphabet] and [strict][strict] proofs choose their ingredients existentially. We instantiate them with the eight displayed rules, the given alphabet, the filtered lists and the displayed order of the pieces. The following is a cost argument for a way to serialize those formulas. The abstract `Printable` proof alone only supplies some polylogarithmic overhead.

1. Form the unary input to the clock during a pass over the input, retaining a copy. Compute $T$ in $O(T)$ time, then $r,L,N$ in binary. The enumerations, row decoder and the forbidden lists for each rule and each of the three possible input symbols (zero, one, absent) are fixed finite data. Hardwire them once for this machine.
2. Stream the four columns in order. For each matrix pass, enumerate $k=0,\ldots,N-1$ in increasing order, reading the corresponding input symbol sequentially or using absent past the end. Test eight guards and visit just the active triples. The [row indices][rules] use a fixed number of additions and multiplications. On $O(\log T)$-bit tapes these cost $O(\log^2 T)$ time per visit by elementary binary arithmetic. Each visit contributes a machine-dependent constant number of names, each easy to emit in [low-bit-first order][codec].
3. For the strict version use [one pass for the auxiliary prefix and another for the matrix][emit]. In a piece, raw clause number $j$ starts its chain at $j(q+1)$ because each preceding clause has $q$ literals. It suffices to advance a local counter. No scan of earlier clauses is needed. The order of the [chains][chain] and the alternating pairs is preserved.

This costs $O(T+(2N+2r)\log^2 T)=O(T\log^3 T)$, including a constant number of rewinds. Correctness uses the original local-rule and game equivalences and the audit’s [truth-preserving conversion][emit]. The construction assumes no algorithm for choosing a machine uniformly from a description of a language.

## Why the sparse proof has a different cost

Apply the [published sparse schedule][sparse] to this strict table. Its $D$ dominates the unpadded length, so $D\ge rd^2$. The [thin-prefix budget][thin] reserves $16(\lfloor\log_2 D\rfloor+1)(D+1)$ before rounding strictly up to a power of two. The final length is **greater than $64rd^3$**. That recipe cannot itself give $O(T\log^2 T)$ bits for this table. Here $T$ is the clock used to generate the table. The [hierarchy argument][hierarchy] instead allows slack in the exponent and only needs the bound on actual outputs. The [first-bit conclusion][first] and the [previous implication check](../strict160/Recheck.md) survive.

This factor is forced by the [thin condition][padded] for this table, even if the schedule changes. Any image formed by prepending one binder uniquely determines the old formula. Decode the pair, drop the first binder and keep the matrix. Thus every thin representation of such an image has the same unpadded length $m$. At total length $s=4b+11$ it must have $b\ge16(\mathrm{level}(s)+1)(m+1)$ with $\mathrm{level}(s)=\lfloor\max(0,\lfloor\log_2 s\rfloor-9)/2\rfloor$. Now $d\le\lfloor\log_2 s\rfloor+1\le16(\mathrm{level}(s)+1)$, so $s>4rd^3$. This concerns retaining the table as the unpadded formula. It is no lower bound for different reductions.

Even having a single length of the form $2^j+11$ for each $n$ does not require this loss. If the thin-prefix condition is dropped, take $B$ as above, $B'=2^{\lfloor\log_2 B\rfloor+1}$, and [prepend one fresh existential binder][pad] to the universal-first strict prefix. The resulting length is $4B'+11\le8B+11$. Count $m$ while writing the unpadded code to a work tape, then [stream the padding bits][bits] and copy the tail. Counting and emitting repeated blocks costs at most $O(\log T)$ per bit. The large fresh name is emitted as a pattern, with no arithmetic on a register of that numerical magnitude. Consequently this smaller schedule eventually fails the thin condition, as it must.

## Reproduction and limits

Run `sh replay.sh /path/to/crypto-notes /path/to/crypto-notes-audit` here with Git history containing the [upstream pin][reduction] and [audit pin][anchor], Python 3.9+ and Lean 4.34.1 via Elan. The second path defaults to this audit checkout. [The extractor](extract.py) reads the eight pairs of bounds and specializes their arguments to a single input. It includes the source definitions of binary names, literals, clauses, chains, renamings and padding arithmetic. It drops the `ext` attribute and an unused simplifier argument from the copied `pack_cons` proof for a standalone Std run.

[The Lean checks](Table.lean.in) prove the schedule counts, the exact chain counts for every fixed-width piece, the combined arithmetic estimate given the clause bound, the auxiliary slot bound, the prefix digit lower bound and the padding comparisons. See [expected](expected.log) and [independent replay](verified.log). The identification of the table with those counts, finite alphabet bound, overall bit upper bound, asymptotic printer analysis and interpretation of the lower bound are source-level arguments. This replay does not compile the original machine proofs or establish a running time for all witnesses to their existential conclusions.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/intro.tex#L34-L43
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/qbf.tex#L9-L17
[remark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/qbf.tex#L31-L37
[clock]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L17-L19
[reduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Reduction.lean#L32-L52
[rules]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Referee.lean#L12-L67
[alphabet]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Instance.lean#L132-L155
[prefix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Instance.lean#L54-L67
[local]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/LocalRules.lean#L22-L34
[names]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/LocalRules.lean#L47-L61
[forbid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/LocalRules.lean#L78-L114
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Sanity.lean#L318-L343
[codec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L119-L145
[anchor]: https://github.com/Deicyde/crypto-notes-audit/blob/c3cf57fe02bdcadef2afb3afc36764d58800d9e6/v1-audit/160/Review.md
[strict]: https://github.com/Deicyde/crypto-notes-audit/blob/c3cf57fe02bdcadef2afb3afc36764d58800d9e6/note-160-strict/StrictReduction.lean#L75-L96
[emit]: https://github.com/Deicyde/crypto-notes-audit/blob/c3cf57fe02bdcadef2afb3afc36764d58800d9e6/note-160-strict/PrintStrict.lean#L47-L79
[chain]: https://github.com/Deicyde/crypto-notes-audit/blob/c3cf57fe02bdcadef2afb3afc36764d58800d9e6/note-160-strict/Piece.lean#L19-L35
[rename]: https://github.com/Deicyde/crypto-notes-audit/blob/c3cf57fe02bdcadef2afb3afc36764d58800d9e6/note-160-strict/Combine.lean#L15-L27
[alternate]: https://github.com/Deicyde/crypto-notes-audit/blob/c3cf57fe02bdcadef2afb3afc36764d58800d9e6/note-160-strict/Alternation.lean#L15-L31
[sparse]: https://github.com/Deicyde/crypto-notes-audit/blob/c3cf57fe02bdcadef2afb3afc36764d58800d9e6/note-160-strict/Sparse.lean#L43-L95
[thin]: https://github.com/Deicyde/crypto-notes-audit/blob/c3cf57fe02bdcadef2afb3afc36764d58800d9e6/note-160-layout/Thin.lean#L15-L17
[hierarchy]: https://github.com/Deicyde/crypto-notes-audit/blob/c3cf57fe02bdcadef2afb3afc36764d58800d9e6/note-160-strict/Partial.lean#L23-L47
[first]: https://github.com/Deicyde/crypto-notes-audit/blob/c3cf57fe02bdcadef2afb3afc36764d58800d9e6/note-160-strict/Sparse.lean#L151-L162
[pad]: https://github.com/Deicyde/crypto-notes-audit/blob/c3cf57fe02bdcadef2afb3afc36764d58800d9e6/note-160-layout/FreshPadding.lean#L172-L179
[bits]: https://github.com/Deicyde/crypto-notes-audit/blob/c3cf57fe02bdcadef2afb3afc36764d58800d9e6/note-160-layout/FreshPadding.lean#L19-L30
[padded]: https://github.com/Deicyde/crypto-notes-audit/blob/c3cf57fe02bdcadef2afb3afc36764d58800d9e6/note-160-layout/PaddedFormat.lean#L17-L19
