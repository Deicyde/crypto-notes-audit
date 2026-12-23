# Note 177 · No subset works with equal weights

**With no positions fixed, Lean accepts a set of rows for which the paper rejects every nonempty subset.** The [authors disclose the move to arbitrary probability distributions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/README.md#L46-L52). The question is whether one could always recover the paper's condition by keeping fewer rows. The answer is no, even when all weights are positive and the largest is just twice the smallest.

**December 23 follow-up.** The [impact analysis](https://github.com/Deicyde/crypto-notes-audit/blob/main/finding-57/README.md) shows how the difference reaches the first deletion step and why both main results survive.

## What is being compared?

Each [row](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/game.tex#L19-L22) assigns a label to every vertex. Number the (copy, potential) labels from 0 to LM−1. In this report write 2r = LM for the alphabet size. Take the empty partial row, a constant score of zero and a target of zero. The test is that prescribing labels at any j positions has probability at most 1/rʲ.

* The [paper's definition of attainment](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L6-L14) asks for a nonempty subset on which **equal** weights meet the test.
* [Lean's spread and attainment predicates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/SpreadRows.lean#L14-L22) ask for **some** probability distribution supported on the allowed rows.

## Six positions suffice

Take any integer r ≥ 6. Call labels 1 through r low, and r+1 through 2r−1 high. The remaining label is 0. Index six positions by the pairs 12, 13, 14, 23, 24, 34. Write R = r⁶.

| Rows | How many | Weight per row before normalization |
|---|---:|---:|
| For each position, put 0 there and low labels everywhere else. Omit the all-ones choice on the five other positions. | 6(r⁵−1) | 1 |
| Take distinct rows with all six labels high, in lexicographic order. | R−6r⁵+4 | 1 |
| For each i from 1 to 4, put 0 on the three pairs containing i, and r+1 elsewhere. | 4 | 1/2 |

The all-high block fits because (r−1)⁶ ≥ R−6r⁵+4. For instance, among the R words on r symbols, the six sets having a designated symbol at a given position each have size r⁵. Even subtracting just the overlap of the first two saves r⁴ words. The R−2 ordinary rows and four special rows have total weight R. Divide all weights by R.

## Why the weighted test passes

For j prescribed positions the weight limit before normalization is r^(6−j). The empty prescription is immediate.

* With two or more zeros, at most one special row matches and no ordinary row does. With just one zero and nothing else prescribed, the weight is (r⁵−1) + 2·(1/2) = r⁵. With one zero and further labels, the low choices allow at most r^(6−j) completions, and the high choices only allow special rows of combined weight at most 1.
* Without zeros, a mix of high and low labels matches nothing. All low labels give at most (6−j)r^(5−j) matches for j ≤ 5, and none for j = 6. This meets the limit since r ≥ 6.
* For high labels only, the ordinary count is at most (r−1)^(6−j). Special rows add at most 2 and can contribute only for j ≤ 3. In that range the gap to r^(6−j) is at least 2.

## Why equal weights fail even after deleting rows

A full six-position prescription can pick out one row. The limit 1/R therefore forces a uniform subset to have at least R rows. If it retains t special rows, it must have t ≥ 2 and can omit at most t−2 ordinary rows.

Any one position can have at most ⌊(R+2)/r⌋ = r⁵ zeros. For every pair of retained special rows i and j, position ij has both special zeros on top of the r⁵−1 ordinary zeros. At least one ordinary row must be deleted there. **Every ordinary row has at most one zero**, so these deletions must be distinct.

| Special rows retained | Ordinary deletions allowed | Ordinary deletions needed |
|---:|---:|---:|
| 2 | 0 | 1 |
| 3 | 1 | 3 |
| 4 | 2 | 6 |

For r = 6 the [Python check](weighted_rows.py) verifies 172,188 positive-weight patterns over 46,658 distinct rows. The [standalone Lean proof](Deletions.lean) shows that the six deletion requirements and the budget cannot hold together for any choice of the four special rows. The reduction to those inequalities and the proof of the weighted bounds for general r are the arguments above. [Lean output](Deletions.log)

## The paper's larger instances

The [game parameters](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/game.tex#L5-L9) have r ≥ 6 and N ≥ 6. For the remaining N−6 positions, take the product with all low-label strings, independently and uniformly. The weighted test still holds. If a uniform subset passed, every suffix would have probability at most 1/r^(N−6). There are exactly r^(N−6) possible suffixes, so each must have that probability. Fixing any suffix and dividing the joint bounds by its probability would give a passing uniform subset on the six positions, which is impossible.

This separates the two predicates for **one specified partial row**. Lemma 4.1 allows the partial row to vary and an exceptional set. The example does not disprove that lemma or the main result. The [proof of the intermediate existence result](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/SpreadRows.lean#L26-L46) itself conditions a uniform distribution on a set.

[Finite check at r = 6](weighted_rows.py) · [Output](weighted_rows.log) · [Reproduction](README.md)
