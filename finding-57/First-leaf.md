# The first deletion step can change on a valid leaf

Start with **all rows and all columns**, as in [the paper's first deletion step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L97-L104). There is a legal first node where the paper's equal-weight test discards every row in the node's triangle, while Lean's weighted test retains a fraction (M−2)/(M−1) of them. The denominator here is the set of rows in the triangle. The deletion bound uses a much larger denominator.

## A leaf with just two scores

Use the [standard game](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L136-L153) with M = 2ᵏ potentials, L copies per vertex, N vertices and 2r = LM labels. Take parameters with M ≥ 4, b = max(6,w+1) ≤ N−1 and a row score limit R ≥ 2. The [standard estimates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L54-L84) give the required conditions for w ≥ 160. The arithmetic check also verifies a smaller concrete example at w = 4.

On the N−1 **nonroot** positions let W be [the extended row set](Exceptions.md) with b active positions and N−1−b low-label suffix positions. Its properties needed here are independent of the suffix length.

* A probability distribution on W satisfies all the probability caps with no positions fixed.
* With at most w positions fixed, any equal-weight subset that satisfies the caps must fix at least one position to the designated label 0, whose potential is zero.

Let T consist of rows whose root uses the first copy, with any potential p between 1 and M−1, and whose remaining labels belong to W. For a column, let q be the entry's potential at that root copy. Define Y₀ by q = 0 or q > M.

| Score | 1 | 0 |
|---|---|---|
| Row a | In T | Outside T |
| Column b | Outside Y₀ | In Y₀ |

The [triangle](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L116-L134) consists of the pairs with a > b, exactly T × Y₀. It contains half of all columns for each row in T. It is a legal leaf because these pairs share one differing input bit. After the [encoding offset](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L75-L84), the [first start weight](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L99-L115) is 2M−p on a row and 2M−q on a column. Bit k, numbered from zero, is one throughout M+1 to 2M−1, and zero at 2M and below M.

## Which rows survive?

At this first step the row test uses all rows with score at least the row being tested. For a member of T the eligible set is exactly T.

**The root must be fixed under either test.** If it were free, every one of its M−1 possible labels would have probability at most 1/r. Their sum is less than one.

**Paper.** After fixing the root, a uniform subset projects one-to-one onto a uniform subset of W. By the second property above, some nonroot position with potential zero must also be fixed. Shifting just that position down is impossible. All rows in T fail the [shifting test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L20-L29).

**Lean.** For p ≥ 2, fix just the root. The weighted distribution on W works at p and at p−1. These handle both possible subsets of the fixed positions, the empty subset and the root itself. For p = 1, every positive downward shift leaves the permitted range of T. Thus exactly the rows with p ≥ 2 pass [Shiftable](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Shifting.lean#L13-L34).

**Other rows and columns.** At row score zero, the eligible set is the full space. A uniform law with no positions fixed works under both definitions. Every column passes [DenseBelow](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/DenseColumns.lean#L40-L43). For a column of score one all columns qualify. For a column of score zero, the conditional fraction in Y₀ is one if the root copy is fixed and one half otherwise. Both exceed [θ](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Extension.lean#L132-L135).

## Can the extra rows produce a state inside this leaf?

**No.** A [state](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Extension.lean#L163-L166) inside this triangle would have to fix the root, by the same probability bound applied to any subset of T. Its fixed root potential would satisfy 1 ≤ p < M. Positive [column density](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/DenseColumns.lean#L13-L14) on the fixed copies would require some column in Y₀ agreeing at that copy, so q = 0 or q > M. But [root safety](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Safe.lean#L23-L34) requires q−p = 0. The ranges are disjoint. Thus the extra rows cannot create the state used to carry the proof to a contradiction, even under unequal weighting.

## The two denominators

There are (rᵇ+2)r^(N−1−b) rows in W. Each positive root potential has exactly that many extensions.

| Question | Exact fraction |
|---|---:|
| Where do the tests disagree **inside T**? | (M−2)/(M−1) |
| How much of the **entire row space** is T? | ((M−1)/(LM)) · (1+2/rᵇ) · 2^(1−N) |
| Where do the tests disagree **among all rows**? | ((M−2)/(LM)) · (1+2/rᵇ) · 2^(1−N) |

At w = 4, the standard parameters give k = 64, N = 326 and L = 665,600. The two tests disagree on all but one of the 2⁶⁴−1 positive root potentials in T. Yet even discarding **all** of T costs less than 2⁻³⁴⁴ of all rows. The first step is allowed to discard 1/8. This small loss is specific to the example. The general argument uses the full per-node allowance.

## Can the leaf belong to a complete proof graph?

Yes, if the graph can be long. Use two more rectangles, T × (all columns outside Y₀) and (all rows outside T) × (all columns). Partition each of those into singleton pairs. Every pair has a differing input bit because [WIN is monotone, accepts every row and rejects every column](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Instances.lean#L34-L76). A singleton pair therefore forms a leaf. Merge singleton columns within each row, then rows with the same set of columns. Every resulting rectangle A × B has binary scores given by membership in A and nonmembership in B. Merge the two parts with rows T, then merge with its complement. Only the original leaf covers its own pairs.

That completion uses more than 2^(w−3) nodes. Even a single outside row paired separately with all columns takes more leaves than this. The example reaches the actual [row deletion operation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L68-L86) and can occur in a complete abstract graph. It does not produce a short graph violating Theorem 3.4.

There is a further distinction for the [circuit reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/RealCircuits.lean#L24-L35). An input wire uses the full differing-bit rectangle, which drops the restriction to W. On that full rectangle both tests accept p ≥ 2 using the uniform distribution on all nonroot rows, and both reject p = 1. The constructed leaf is a strict subset of that rectangle. No claim is made that either main reduction generates it.

[Root bit and shift checks in Lean](Leaf.lean) · [Parameter check](first_leaf.py) · [Exact output](first_leaf.log) · [Main proof analysis](README.md)
