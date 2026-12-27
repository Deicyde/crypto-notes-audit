# Note 192 · Do huge variable numbers change the theorem?

**All variable numbers can be made smaller than the number of distinct variables while keeping every requested length tuple.** This checks the significance of [finding 54](../../note-192/Names.md). One index in the chosen construction for x⁶⁴ needs roughly 678 petabytes in ordinary binary. The theorem does not require those numbers.

## What must be preserved

[Paper Theorem 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/tex/intro.tex#L17-L23) requires a computable equation for each polynomial in d variables. Across **all** its solutions, the lengths of the d designated words must be exactly the polynomial's zeros in natural numbers. Preserving just the existence of a solution would miss the point. The [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Statements.lean#L33-L42) also fixes the designated indices to 0 through d−1 and explicitly requires each to occur.

The [actual reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Reduction.lean#L81-L91) proves more than the [final statement uses](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L18-L24). Every variable occurs once on each side, and every index mentioned in a constraint occurs in the equation. These are the [strict regularity conditions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Definitions.lean#L43-L79) used below.

## The check

Keep the first d names. List the remaining names in their order on the left and number them d, d+1, and so on. Apply the same change on the right and in every term of every affine constraint. If the left side has k variable occurrences, all indices in the result are below k. Because there are k distinct variables, no smaller range of consecutive nonnegative integers suffices.

[Dense.lean](Dense.lean) checks both directions. Given a solution of the new equation, look up each old variable by its new number. Conversely, given an old solution, use the original left-hand list to look up the old name for each new one. The inverse is needed only on names that occur, including those in constraints. Both maps fix the d selected words. The proof covers d = 0, unrestricted alphabets, repeated terms in the affine constraints and empty words.

| Lean result | Guarantee |
|---|---|
| `inverse`, `bound`, `all_names` | The numbering can be undone on every used name. All designated variables still occur. Both sides and the constraint indices satisfy the bound. |
| `strict`, `pull`, `push` | The renamed instance remains strictly regular, with a solution transfer in either direction. |
| `projection`, `exact_lengths` | Every predicate on the selected **words** is preserved under existential quantification. In particular the exact set of length tuples is unchanged, for any target set of zeros. |

**Why Theorem 1.1 survives.** The [undecidability proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L46-L73) fixes one strictly regular instance with an undecidable set of first lengths. Only the extra constraint setting the first length to n changes. Taking d = 1 leaves this set unchanged, so large names supply no additional power to that proof.

**Limit.** This is a transformation of a given equation. Running it after constructing huge integers still incurs the initial cost. The proofs establish the semantic and index bounds. They do not formalize the computability of the new transformation in Mathlib, give a fast implementation of the full reduction, or recheck the earlier byte estimate. The original [computability guarantee](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Reduction/Computable.lean#L72-L76) has no resource bound.

## Reproduction

With Lean 4.34.1, run `sh replay.sh /absolute/path/to/crypto-notes` in this directory. [The extraction](extract.sh) copies the original data types and predicates and three renaming definitions from the pinned source, replacing the Mathlib import with Std and notation for natural numbers and integers. [The replay](replay.sh) compares that file with [Source.lean](Source.lean), compiles both modules in a fresh directory and compares [eight axiom reports](expected.log). The upstream proof of the reduction and its use in the main theorems were inspected separately.
