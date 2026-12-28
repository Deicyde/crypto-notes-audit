# Note 140 · A grid that forces every query

For every positive A and B, a two-index example satisfying [Theorem 9.1(c)][paper] forces **AB distinct queries on one input**, however many rounds are allowed. If every input uses at most min(A, B) rounds, **one batch on that same input must contain at least max(A, B) queries**. The [upper bound](../upper/Upper.md) attains both limits.

This checks the product and the batch width separately from any lower bound on the number of rounds. One round of AB queries is enough on this grid.

## The example in the formal model

Use A rows and B columns of Boolean coordinates with fair marginals. Let G mean each row contains a one. Take the two ordered indices false < true and the following real-valued functions.

| Index | a | b |
|---|---|---|
| false | Indicator of G | 1 |
| true | 1 | Number of all-zero rows |

This rectangular version of the [paper's grid][example] uses the indicator in place of the number of ways to choose a one in each row. The support is the same. The [formal hypothesis][statement] on a asks only for certificates. One witness per row gives a certificate of size A. The empty-row count is a sum of indicators, each depending on B coordinates, as required by the [degree definition][degree]. The two nonconstant functions have complementary supports, so the one ordered disjointness test holds.

The [upstream square example][square] proves a lower bound for a tree reading one bit at a time. Here [Grid.lean](Grid.lean) works directly with [parallel reads, leaves, total queries and distinct coordinates][tree]. By [the separation requirement][separation], any leaf containing a grid satisfying G must output false. Any leaf containing a grid failing G must output true. In particular these grids cannot occupy the same leaf.

## A path that reads every cell

Maintain the rule that a row has a one **among the queried cells** exactly when all of its cells have been queried.

1. Initially this holds because B is positive. Given a batch, keep all previous answers. Answer one on newly queried cells of rows that the batch completes. Answer zero on all other new cells. This works for repeated queries, empty batches and batches completing several rows at once.
2. Induction on the actual tree gives a single full input x realizing these choices. The induction first fixes the answers for the next batch, then obtains a total input agreeing with every answer fixed so far. Thus x genuinely follows the specified branch at every step.
3. At the resulting leaf, filling every unread cell with one makes G true. If any row were unfinished, filling every unread cell with zero would make G false. Both completions agree with x on every queried coordinate, contradicting separation. All AB cells were queried and x satisfies G.

`all_cells` establishes this conclusion. `path_cost` bounds the number of queries on one path by its own number of rounds times its largest batch. Hence `peak_necessary` forces a batch of width at least max(A, B) on the path just constructed, using a round bound only on actual inputs. For structural caps of r rounds and w queries per batch, `width` gives AB ≤ rw. Finally `sharp` applies the independently verified upper construction to these same functions. It supplies a tree with min(A, B) rounds or fewer, batch size at most max(A, B), and worst-case total exactly AB.

## Replay

Use the sibling [upper proof](../upper/Upper.lean) in its published location. From this directory, with the pinned source checkout and its Mathlib dependencies, run

```sh
review="$PWD"
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake env sh "$review/replay.sh" "$SOURCE"
```

[The extractor](extract.py) combines the sibling extraction with this proof. The square-grid lower bound is not a premise. [The script](replay.sh) rejects warnings and proof placeholders. The [expected](expected.log) and [replayed](verified.log) logs contain 11 upper-bound reports and 14 grid reports from Lean 4.34.1.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/supports.tex#L5-L17
[example]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/disjoint.tex#L7-L11
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Statements/DisjointSupports.lean#L55-L60
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Degree.lean#L8-L20
[square]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Sharpness/Grid.lean#L42-L82
[tree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Definitions/ProductSpaces.lean#L94-L123
[separation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Statements/DisjointSupports.lean#L25-L38
