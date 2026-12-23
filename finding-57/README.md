# Does finding 57 affect Note 177's main results?

**No. It changes which individual rows the proof can keep. Both main lower bounds survive.** The paper asks for equal probability on a subset. Lean allows unequal weights. The [authors disclose this change](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/README.md#L46-L53). Our original example showed that the two conditions can disagree even if the subset is chosen freely. We checked what happens when the proof is also allowed to choose which positions to fix.

[December 23, 2026 follow-up to finding 57](https://github.com/Deicyde/crypto-notes-audit/blob/f92afb8fdd8b540dd6fca5fbf93e7c80a164cc06/statement-comparisons/Weighted-rows.md) · [Upstream source](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients)

## The difference reaches the first deletion step

* **Original example.** If up to five positions may be fixed, 46,654 of the 46,658 rows pass the paper's first test. The four remaining rows fail. At six positions all pass. Assigning potential zero to label zero makes the next test, which requires moving fixed values down, fail on every row for budgets one through five. [Counts and extension to larger budgets](Exceptions.md).
* **A valid first leaf.** We embedded the extended example in a two-score node starting with the full row space. At w = 4 the paper's shifting test drops every row covered by that node. Lean keeps all but one of the 2⁶⁴−1 positive root-potential classes. The entire affected set occupies less than 2⁻³⁴⁴ of all rows. The extra rows still cannot form a valid state at this node. The paper allows a loss of 1/8. [Construction, exact fractions and scope](First-leaf.md).

The small fraction in that example alone cannot settle the theorem. Two general arguments explain why the change is harmless to the main conclusions.

## 1. Equal weights recover the required counting bound

The [paper's Lemma 4.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L4-L17) bounds failures among **all** rows. Suppose Z is a set of failing rows larger than the allowed fraction 2⁻ʷ. Write 2r for the alphabet size, U for the number of all rows, and Z(α) for the rows of Z extending a choice α of i fixed labels. Choose α maximizing

> rⁱ · |Z(α)|.

The empty choice gives |Z| > U/2ʷ. Fixing i positions leaves at most U/(2r)ⁱ completions, so the maximum is at most U/2ⁱ. Hence i < w, and Z(α) is nonempty. Adding any j further prescriptions cannot increase the maximum. At most a fraction 1/rʲ of Z(α) can meet them. **The uniform distribution on Z(α) already satisfies every bound.** Its minimum-score row attains its own score, contradicting membership in Z.

[Uniform.lean](Uniform.lean) proves this counting argument for distinct finite rows using the elementary completion bound as a hypothesis. Natural-number scores suffice because the scores on a finite set can be ranked with ties preserved. For the game, take U = (2r)ᴺ and let each partial assignment be a pin. The completion bound follows by choosing the remaining N−i labels freely. The [original Lean existence proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/SpreadRows.lean#L26-L51) also conditions a uniform law on a set. That fact concerns the witness it constructs. It does not make every allowed witness uniform.

For [Lemma 4.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L20-L29), a row failing the shift test either failed Lemma 4.1 or is lowest along a direction of shift. For a fixed score, set of positions and direction, there is at most one lowest successful assignment on each line of shifts. Counting those lines costs at most w/M. There are at most R scores and (2N+1)ʷ choices of positions and direction. The [parameter bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L139-L147) gives

> R · (2N+1)ʷ · w/M ≤ 2⁻ʷ.

The two losses add up to at most 2¹⁻ʷ. Lean's [lowest-row argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Shifting.lean#L38-L76) works for an arbitrary predicate. Its [application to attainment](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Shifting.lean#L78-L101) uses only that count and Lemma 4.1. Requiring uniform subsets throughout therefore preserves the budget. It can change the sets retained at each step.

## 2. The step consuming the weights needs only a probability bound

In [the paper's extension argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L86-L94), each row requests a partial set of answers from a column. The requested positions may depend on the row. The proof needs an upper bound on the probability of matching any j given answers.

If the request is possible, the j copies refer to distinct vertices. At a given vertex the copy identifies the first part of the row label. The requested potential is the original potential plus a gap fixed before sampling. Subtracting that gap identifies the second part. Matching those answers therefore implies matching j specific row labels. The probability of the former event is at most the probability of the latter, at most 1/rʲ. An impossible request has probability zero.

This works for **any** distribution obeying those caps. [Lemma 4.4 in the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L45-L48) already accepts such a law. Lean [transfers the caps](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Extension.lean#L110-L130), applies the [random-request lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/SpreadLemma.lean#L83-L96) under its [spread condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/SpreadLemma.lean#L17-L26) and [extracts a row in the support](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Extension.lean#L163-L187). [Answers.lean](Answers.lean) independently checks the transfer for arbitrary row-dependent requests. No step needs to turn the unequal weights back into equal ones.

## Where the main theorems enter

[Theorem 3.4](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Statements.lean#L75-L79) rules out a graph that is simultaneously short, covers every pair and uses few scores at every node. The [proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L45-L123) uses the extension argument to rule out a surviving state inside a harmless node. It uses the shift bound to limit row losses, starting from the entire space.

At most 2^(w−3) nodes can discard at most 2^(w−3) · 2^(1−w) = **1/4** of all rows. At least 3/4 remain. The independent column estimate leaves more than half of the columns. The [initial state argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L93-L101) needs only more than half of each. Uniform sampling on a surviving set of density greater than half also works directly, since a nonempty j-position prescription then has probability at most 2/(2r)ʲ ≤ 1/rʲ. This yields the same contradiction under either convention.

| Conclusion | Path from Theorem 3.4 |
|---|---|
| [Theorem 1.1 · Cutting planes](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Statements.lean#L15-L24) | [Long refutations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/SmallCoefficients.lean#L77-L83) → [standard family](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Separation.lean#L39-L62) → [main result](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Main.lean#L31-L54) |
| [Theorem 1.2 · Monotone circuits](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Statements.lean#L50-L55) | [Large circuits](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/RealCircuits.lean#L42-L56) → [game bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Main.lean#L108-L125) → [main result](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Main.lean#L139-L151) |

Neither conclusion takes a spread witness as an input. The conclusion here is specific to the weighting discrepancy. The example does not settle independent questions about other parts of the proofs.

## Reproduction

Use Python 3.11 or later and Lean 4.34.1 with its standard library. Run these commands here or in the extracted archive.

```sh
set -eu
export LC_ALL=C
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp -d)
for f in weighted_rows exception_counts first_leaf
do
  python3 -B "$f.py" > "$out/$f.log"
  diff -u "$f.log" "$out/$f.log"
done
for f in Uniform Answers Leaf
do
  lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false "$f.lean" > "$out/$f.log"
  diff -u "$f.log" "$out/$f.log"
done
```

The Python checks cover the [original six positions](weighted_rows.py), [extra choices of positions](exception_counts.py) and [first-leaf arithmetic](first_leaf.py). The Lean checks cover the [uniform counting lemma](Uniform.lean), [transfer to requested answers](Answers.lean) and [root bit, incompatible root potentials, shift arithmetic and total loss](Leaf.lean). The source trace, general row construction and correspondence with the paper are mathematical arguments in these reports. The checks are standalone. This review did not rebuild Note 177 with a changed definition or recheck every upstream dependency.
