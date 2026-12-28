# Note 174 · Which variable names can the reduction print?

**Every reduction satisfying Theorem 11.7 must be able to print arbitrarily many distinct variable names efficiently.** On each unsatisfiable input, if the output has $N$ literal occurrences, it must contain at least $\lfloor N^{1/100}\rfloor$ distinct variables. This follows from the theorem's proof bounds alone, independent of the selected construction.

This narrows the scope of [finding 71](../../note-174/README.md). The [earlier repair](../../note-174-bits/Repaired.lean#L47-L67) accepts arbitrary coded **input** names and returns a formula with unary natural numbers. It works as stated. An equally general choice of **output** names requires an additional condition. The [paper][paper] and [Lean specification][spec] pass this check. The formal theorem already has all unary natural numbers available. Its [random-formula lower bound](../../v1-audit/174/README.md) is independent of this reduction.

## An exact condition

Keep the original input and all guarantees in [Theorem 11.7][spec], including polynomial time in [encoded input bits][time]. Allow the output formula to use only names from a fixed subset of a fixed [coded type][coding]. Proofs range over that type, including variables absent from the formula. Then the reduction exists **if and only if** one algorithm, given $d$ in unary, prints a list of $d$ distinct allowed names in polynomial time in $d$. The list may depend on $d$ and need not extend the previous list. No recognition algorithm for the allowed set is assumed.

**Necessity.** With $q$ distinct variables in an unsatisfiable formula, [ordinary resolution][complete] supplies a refutation in fewer than $2^{q+1}$ lines. The [conversion to parity resolution][convert] keeps the line count. On the hard branch the [lower bound][size] thus gives $2^{N^{1/100}}<2^{q+1}$, proving the claimed floor bound.

Take one negative unit on variable 0, one positive unit on 0, then $d^{100}$ more copies of the positive unit. This is an unsatisfiable input of width one. The [formal definition][cnf] allows repeated clauses and widths up to three. There are $d^{100}+2$ occurrences and exactly $8d^{100}+15$ bits. Since $N\ge d^{100}+2$, collect distinct names from the output in order of last occurrence and take the first $d$. The input can be printed in polynomial time in $d$. The reduction takes polynomial time on it. Removing duplicates by pairwise comparison of the encoded trees is polynomial in the output length. No shortest proof needs to be found.

**Sufficiency.** Apply the [original reduction][original] and request one fresh name per literal occurrence of its output, plus a spare default. Match the occurrence list to the fresh list in order, reusing the name at the **first** occurrence of each old variable. Distinct old variables used in the formula have distinct images. Undo this assignment by a total reverse map, with an arbitrary default on other names. All scans, comparisons and copies are polynomial in the original input bit length because the first reduction's output and the fresh list are both polynomially bounded.

Renaming preserves literal count. A satisfying assignment would pull back to the unsatisfiable original output. Rename an ordinary proof forward on the easy branch. Rename a parity proof back on the hard branch. In the latter step every target assignment pulls back along the reverse map, so each semantic inference remains valid. Only the axioms need the round trip to recover the original names. This handles proof lines that introduce variables absent from the formula. Both operations preserve the exact line count. Compare the [upstream renaming argument][rename].

The same reasoning works for a fixed nonempty coded input type by the earlier normalization and by using a fixed input name in the probe. Nonemptiness is relevant to necessity. With no input variables at all, every input has zero literal occurrences.

## A restriction that breaks the theorem on the original tape

Keep the very same [unary code][unary] and allow only output names $1,2,4,8,\ldots$. Let $B$ denote output bits. For $q>0$ distinct names at least one is $\ge 2^{q-1}$, so $B\ge 2^q$ from that name alone. The inequality also holds at $q=0$ because even an empty list takes one bit.

The probes therefore force at least $2^d$ output bits. For a proposed clock $(\text{input bits}+1)^c$, the explicit choice $d=2^{2c+12}$ makes the clock too short. The [machine][machine] prints at most one bit per step. [Clock.lean](Clock.lean#L40-L64) proves impossibility even after dropping the short-proof size limit and rounding the exponent in the long-proof requirement down to an integer. The contradiction uses the full input-bit budget.

This also explains why the [automation consequence][consequence] needs care when changing the formula alphabet. On formulas using only those powers of two, **proof writing is unconditionally polynomial in input bits**. An unsatisfiable formula with $B$ bits has fewer than $2B$ lines in some parity refutation. One can find such a proof by branching on the $q$ variables. At each of the $2^q\le B$ leaves, use an actual input clause falsified by that assignment. At every internal node derive the clause saying the assignment to the preceding variables is wrong. This follows from the two child clauses because any extension takes one of those two branches. At the root it is the empty clause. If $q=0$, an empty input clause itself suffices. This produces $2^{q+1}-1$ lines of $O(B)$ bits each and uses polynomially many scans. It does not require deciding anything about unrestricted formulas. The upstream [automation equivalence](../../note-174-automation/README.md) for all unary names stands.

## Reproduction and scope

Run from this folder with Git, elan and Lean 4.34.1.

```sh
sh replay.sh /absolute/path/to/crypto-notes
```

The [runner](replay.sh) reads Git objects from the pinned commit. It compiles the original seven proof-system modules and Turing machine directly, then the [needed encoding declarations](tape.sh) and [time definitions](sparseClock.sh). The latter extracts use `Nat` for `ℕ`. One Mathlib list injectivity lemma is proved locally. Warnings are errors. The [expected](expected.log) and [replayed](verified.log) logs contain 31 matching axiom reports.

* [Relabel.lean](Relabel.lean) checks the two proof translations and the assignment of supplied names. Its size predicates are parameters, so the two numerical bounds can be retained unchanged.
* [Supply.lean](Supply.lean) proves the probe properties, the lower bound on distinct names and extraction of exactly $d$ names using the original completeness and conversion theorems.
* [Sparse.lean](Sparse.lean) proves the tape counts and the short-proof bound. [Clock.lean](Clock.lean) compares them with the actual machine clock.

For the extraction, Lean assumes the elementary integer consequence of the real bound. If $d^{100}\le N$ and $2^{N^{1/100}}\le S$, then $2^d\le S$ by monotonicity. The final rounded impossibility theorem has no such premise. The real comparison, the polynomial-time implementations in the general equivalence, and the algorithm for printing the branching proof are written arguments. This replay does not rebuild the whole note.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/lifting.tex#L107-L124
[spec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Statements.lean#L115-L150
[time]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/PolyTime.lean#L7-L25
[coding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L73-L105
[complete]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Resolution/Basic.lean#L34-L78
[convert]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/ParityResolution/Basic.lean#L46-L76
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Definitions.lean#L17-L34
[cnf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CNF.lean#L9-L31
[original]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch.lean#L22-L50
[rename]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Renaming.lean#L13-L58
[unary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L119-L123
[machine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/TuringMachine.lean#L49-L73
[consequence]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Consequences.lean#L59-L87
