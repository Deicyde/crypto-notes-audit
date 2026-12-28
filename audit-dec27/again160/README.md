# Note 160 · Does the QBF repair depend on enormous unused names?

**No.** The [earlier repair](../../note-160-strict/README.md) uses unused binders, including one variable whose binary name occupies most of the input. A different uniform printer works with names **1 through $N$ in binder order**, every name occurring in the matrix, exactly three distinct variables in each clause and no duplicate clauses. The quantifiers alternate strictly. Either first quantifier works, fixed separately. The bit length can still be $2^j+11$.

This checks a dependency of [finding 92](../../FINDINGS.md). [Theorem 1.3(b)][qbf] and [Theorem 10.3(b)][ram] concern QBF in general. The [restricted-input remark][remark] has its own paper argument. The [original Lean proof][original] does not formalize that remark. The [previous recheck](../strict160/Recheck.md) and [six-bit transfer](../universal160/README.md) establish the restrictions with the original permissive syntax. Here the lower bound survives a stricter syntax as well. We found no new defect in either numbered statement.

## Why length matters to the machine

The [fixed-length reduction interface](../../note-160-layout/DomainStage.lean#L7-L13) requires **one multitape printer**, and **one length for all inputs of the same length**. In the [RAM argument](../../note-160-layout/DomainStage.lean#L96-L124), two pieces of information depend on the output length. They are the word width and the number of input bits packed into each word. Permitting the length to vary with the contents would invalidate that use of the interface. Merely bounding the maximum output length would not settle it.

Take any closed input of $m$ bits with at most three literals per clause, using the [pinned encoding and semantics][defs]. The following construction computes its own output length. Choose the least $h\ge8$ with $N=2^h\ge32(m+1)h$. Let $L$ be 11 plus the least power of two at least $32Nh$. Both choices of starting quantifier give the same $N$ and $L$. We have $h=O(\log(m+2))$ and $N=O((m+1)\log(m+2))$ by minimality. Indeed, for $h>8$ one has $2^h<64(m+1)(h-1)$ and $h\le2^{h/2}$.

## Make all variables occur

1. Write the prescribed alternating prefix on $1,\ldots,N$. Map the $i$th original binder to the position in $(2i-1,2i)$ with the right quantifier. Positions are increasing, and the [closure condition][defs] makes the renaming unambiguous. Call the last two names $p$ and $q$ in the order of their roles, with $p$ existential and $q$ universal.
2. Drop tautological clauses and repeated literals. For each shortened clause $C$, split it into $C\vee y$ and $C\vee\neg y$ until the width is three, using the first required names from $N-42,N-43,N-44$. These lie outside the mapped positions. Even an empty clause works. Each split preserves the conjunction pointwise. Sort the literals canonically and remove duplicate clauses. This **core** has at most $8m$ clauses.
3. For every $1\le r\le N-2$, include the guard $r\vee p\vee q$, writing a name for its positive literal. This uses every binder. Each further padding clause has the form
   $$\ell_r\vee p\vee\neg w,\qquad 1\le r\le N/2,\qquad N-41\le w\le N-2.$$
   Enumerate the $20N$ pairs in a fixed order, at most once each. The three names are distinct. Guards contain $q$, padding clauses omit $q$, and core clauses omit $p$. The ranges for $r$ and $w$ are disjoint, so the padding clauses remain distinct even if signs change.

The last two choices preserve the core's truth in both quantifier orders. If the core is true, the existential player sets $p$ true regardless of $q$. If it is false, neither choice can help. After eliminating these two choices, every extra binder can be removed because the core depends only on the original moves. This is syntactic occurrence. It does not imply that every variable is strategically necessary.

## The exact cost of a sign

The [tree codec][tree] writes false as `0` and true as `100`. [Lists and pairs][pairs] each charge a bit per node, and [names][digits] use low binary digits first. For a name $x$ with $d$ digits and $s$ ones, a binder or literal with Boolean field $b$ costs

$$4+2(d+s+b)$$

including its list cell. The [positive literal][lit] has $b=1$. A clause costs two more bits than the sum of its literals. The full formula costs three more bits than the total for binders and clauses. Equal digit counts are insufficient. For example the names 7 and 4 differ by four encoded bits.

Each binder or literal costs at most $4h+10\le6h$, and each triple clause at most $12h+32\le16h$. Thus the core costs at most $8m\cdot16h\le4N$. Including all binders and guards gives an odd baseline length $B\le3+22Nh+4N$.

Start the padding clauses with $\ell_r=\neg r$. Each costs an even number from $4h$ to $16h$, because $p,w$ both have at least $h$ digits. Their total capacity is at least $80Nh>L-B$. Take the longest initial segment that fits. At least $8h$ clauses fit since $L-B\ge(8h)(16h)$ by $N\ge32h$. The remaining gap is even and below $16h$. Flip the first literal of the last $t$ chosen clauses to positive, where $2t$ is that gap. Each change adds exactly two bits and preserves the argument using $p$. The length is now **exactly $L$**.

There is even a long common prefix for each orientation at a fixed output length. Write binders, guards, padding and core in that order. The length $L$ determines $h$ since increasing $h$ more than doubles $32\cdot 2^h h$. Only the final $4N+16h+128h^2$ bits can vary. Indeed the core costs at most $4N$, the residual gap was below $16h$, and fewer than $8h$ padding clauses were changed at the end. The indicated suffix is $O(L/\log L)$. This is a different prefix from the earlier single-name padding.

## Uniformity and the lower bound

A fixed multitape machine can do this in $O((m+1)\operatorname{polylog}(m+2))$ steps. Here are the details that matter for uniformity.

* Parse the original bit stream into records with the name's actual digit string, binder index or clause and literal index, and its role. Use binary counters. The total record length is $O((m+1)\log(m+2))$. Never convert a long name to unary.
* Merge-sort the records by digit string, with a binder before its occurrences. Propagate the new index to that group and sort the literals back into clause order. Even a name occupying most of the input is safe. Compare key lengths first, then equal-length keys, rewinding the unconsumed key only by the distance read. Each comparison costs at most the emitted record's length plus logarithmic bookkeeping. Each of the logarithmically many merge passes uses a fixed number of tapes. Normalize, expand and sort the short clauses for deduplication.
* Compute $h,N,L$ with binary counters, count the core and guard costs, and scan the possible padding slots to obtain the segment length and $t$. A second pass prints the selected clauses. Each of $O(N)$ slots takes polynomial time in $h$. No table or advice depending on the input length is supplied to the printer. Only valid width-at-most-three inputs occur in the composition.

For any exponents $1<a<b$ in the fixed-length interface, choose $a<c<b$. Use [`fixed_sparse`](../../note-160-strict/Sparse.lean#L43-L95) at $a,c$ with any minimum length $M$, then run this printer. Its input length $m$ is fixed by the original input length $n$ and is $O(n^c+1)$ by the first printer's running time. The extra polylogarithmic factor fits $O(n^b+1)$. The output length $L(m)$ is fixed by $n$ and exceeds $m$, so the cutoff survives. This proves the same interface for the new inputs, separately for each orientation.

For each $0<\varepsilon<1/3$ this suffices for the [multitape contradiction](../../note-160-strict/Partial.lean#L25-L46) and the [uniform RAM contradiction](../../note-160-layout/DomainStage.lean#L93-L124). The latter needs a uniform processor, fitting inputs and subpolynomial word width. It also covers the [numbered theorem's][numbered] additional constructibility assumptions. The RAM answer must stabilize, so an error may occur *after* the proposed deadline. The [textbook simulation](../../note-160-strict/Sparse.lean#L112-L132) uses the same interface. There is no assertion of a shared failing word or shared hard length between orientations, nor that this printer meets the paper's separate “at most doubling” count for introducing dummy quantifiers.

## Verification boundary

Run `sh replay.sh > verified.log && cmp verified.log expected.log` in this directory with Elan, Lean 4.34.1 and Python 3. The [runner](replay.sh) checks [20 axiom reports](expected.log) and the [finite log](expected-python.log), rejecting warnings and proof placeholders.

* [Codec.lean](Codec.lean) transcribes the relevant preorder code in Std and proves the exact formula cost, two-bit sign change and slot bounds. [Budget.lean](Budget.lean) proves the greedy filling argument for any list meeting the stated cost bounds.
* [Projection.lean](Projection.lean) proves clause splitting and the game transfer on Boolean moves in binder order, assuming the two pointwise implications for the last pair. The mapping of names to slots, syntax checks and implementation time above are written arguments.
* [check.py](check.py) checks 21,760 assignment comparisons and 680 small games. It generates 14 outputs totaling 94,371,994 actual code bits and checks their lengths, distinct clauses, variable usage and common prefixes on repeated length and orientation pairs.

The uniform compiler and its composition with the earlier machine proofs have **not** been formalized end to end. This package imports no upstream or Mathlib modules.

[qbf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/intro.tex#L34-L44
[ram]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L22-L39
[remark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/qbf.tex#L31-L37
[original]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/README.md#L45-L54
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L85-L106
[numbered]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Statements.lean#L39-L54
[tree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L17-L36
[pairs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L83-L105
[digits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L136-L145
[lit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CNF.lean#L7-L21
