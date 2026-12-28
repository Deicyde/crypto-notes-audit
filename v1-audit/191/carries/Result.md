# Note 191 · Can mistakes in a guessed run cancel?

**No.** We checked the step in [Theorem 1.3][paper] where an incorrect guess could have made a nonhalting input look like a halting one. We proved a stronger test in Lean and used it to derive the [same two undecidability conclusions][statement] for the same generators. This adds no numbered finding.

The [earlier check](../README.md) concerns arbitrary products of generators. Here we look inside a path, at the [pattern][pattern] up to its first arrival at the finish. The distinction matters because the loops at the finish can change the linear part while preserving the translation.

## What a single coordinate tells us

Let $g$ be that affine pattern, allowing **any** list of operations with positive guesses, even ones that fail the graph guards. For any integer $X$, pull the target $(X,0)$ back through the full affine map $g$. Read the first coordinate of the result for an even number of operations, or the second for an odd number.

[Endpoint.scalar](Endpoint.lean) proves that the coordinate is zero if and only if $X=6N$ for a natural number $N$ and the guesses form a chain from $N$ to 1 with the right ratio at every step. In that case the entire vector is zero. This checks the [published condition][criterion] on the translation. The test depends on the linear part of the word. Simply ignoring a fixed component of the translation would be a different test.

The key change is to let the unread coordinate be arbitrary. At the last separator the [affine formula][shear] now permits a signed offset $z$ with $6b+w-400z=6$, where $b$ is the previous guessed output and $w$ its carry. The first operation with a nonzero internal carry forces a [persistent carry][persistent]. That would put the absolute value of the left side at or above $204|z|\ge204$. This contradiction forces the offset to vanish. If every operation is passive, the zero initial carry propagates and all ratios and links follow. The empty list is covered separately by the same terminal formula.

## Checks against the paper and the graph

- [Cuts](Cuts.md) compares the paper’s forward recurrence with Lean’s calculation from the other end. [Cut.lean](Cut.lean) proves the residual identity at **every** cut for general blocks and a signed target, even on a miss. The specialization to the paper’s list of operations and its indices is a written calculation. Of [66,789 axis tests](cuts.log), the chosen determinant accepted exactly the 20 hits. The other determinant accepted 33 additional guesses. A [separate calculation](inverse.py) inverted each block directly in [101,367 tests](inverse.log), including the empty list.
- [Persistence](Persistence.md) gives a single permitted machine with arbitrarily long paths that pass the graph guards while a carry stays at $-7182$. The block lengths grow without bound. The second persistence case is essential to this argument, and both sources include it.
- [Signs](Signs.md) goes beyond the paper’s [example][remark]. In a control calculation with every separator sign made positive, an incorrect path for a nonhalting input passes the guards and gives the exact target after cleanup. The published alternating signs reject it. This is a failure only of the modified construction.

## Proof dependencies and reproduction

[The upstream proof][main] uses the affine calculation directly. The [digit expansion][digits] is proved separately. We substituted the stronger criterion in [both directions of the graph argument][graph] and replayed the reduction. The [trace](Full.log) reaches neither the original `correct_of_leaves` nor `not_persistent` from the new theorem. Both proofs still use the active and passive bounds, `Persistent.next`, and the forward construction `leaves_of_correct`, which uses `leaves_cons`. The new one-block calculation adapts that same algebra. Both proofs also share the graph, removal of vertex labels, and the counter-machine theorem.

[Reproduce](replay.sh) with Lean 4.34.1, Python 3 and the pinned checkout. Set `LEAN_PATH` to its built Shared and Mathlib dependencies, then run `sh replay.sh /path/to/crypto-notes` from this directory. For the separate inverse check run `python3 -I -B inverse.py` and compare with `inverse.log`. [The collector](collect.py) joins 14 complete source bodies, the audit proofs and [selected dependency queries](Trace.lean). The 41 axiom reports use only the standard Lean axioms. We checked the source revision of 86 files in the project import closure and reused compiled dependencies. This was a targeted replay, with the machine families and the index correspondence also checked by hand and by exact integer tests.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/intro.tex#L30-L34
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/Statements.lean#L32-L37
[pattern]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Carries.lean#L29-L57
[criterion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L49-L84
[shear]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Group.lean#L113-L147
[persistent]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Carries.lean#L134-L162
[remark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L115-L117
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3.lean#L7-L46
[digits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Digits.lean#L30-L86
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Graph.lean#L176-L202
