# Note 196 · Which walk does the inequality describe?

The [overview](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/README.md#L11-L23) introduces a walk that rests or applies a generator or its inverse. It later says, [“The sum of the squared eigenvalues is at most a mean square”](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/README.md#L33). **Apply that recipe directly to the walk just introduced and it can give 4/3 ≤ 8/9.** The paper uses a different matrix. For the same example its inequality holds.

This is an ambiguity in the overview. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/idea.tex#L7-L13) makes the switch explicit. [Corollary 5.2 in Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/TwistedTraces.lean#L71-L76) requires a hypothesis that our first walk fails. Neither the corollary nor the diameter result is contradicted.

## Four labels suffice

Consider the 24 ways of arranging four distinct labels. Choose uniformly from the 18 permutations left after removing the six that swap exactly two labels. Apply the choice to every label in the arrangement. Staying put is allowed, every move has an equally likely inverse, and any permutation can be reached in two moves.

The inequality compares two counts. Here the transition matrix is symmetric, so the sum of squared eigenvalues is the trace of its square, the expected number of arrangements restored after two independent steps.

* **Left side.** Once the first move is chosen, exactly one of 18 second moves undoes it. That restores all 24 arrangements. Every other choice restores none. The expectation is 24/18 = **4/3**.
* **Right side.** The possible shuffles of the first two positions are to leave them alone or swap them. In one step the expected unchanged count is 24/18. The expected swapped count is zero, because every move that would swap just those two labels was excluded. Averaging the two squared expectations gives ((4/3)² + 0²)/2 = **8/9**.

Why can this happen? Having an equally likely inverse makes the matrix symmetric, but a symmetric matrix can still have negative eigenvalues. Give an arrangement value +1 if it starts with label 0, −1 if it starts with 1, and 0 otherwise. Averaging over the 18 moves multiplies this function by **−1/9**. The [matrix check](196/four_points.py) verifies that identity on all 24 arrangements.

## The switch that makes the proof work

Draw independent moves *g* and *h*. Apply *h* and then undo *g*. An arrangement returns to its start precisely when the two moves would have sent it to the **same destination**, wherever that is. This is the event that [Lean counts to measure mixing](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Definitions.lean#L44-L55).

The comparison walk has 18² = 324 equally likely ordered pairs. Several pairs produce the same permutation, so their multiplicities matter. Each row uses its own walk for both sides.

| Walk | Expected unchanged | Expected swapped | Two-step trace | Mean square | Bound holds? |
|---|---:|---:|---:|---:|---|
| Original move | 4/3 | 0 | 4/3 | 8/9 | No |
| Comparison move *g*⁻¹*h* | 432/324 | 288/324 | 740/729 | 104/81 | Yes |

Of the 324² pairs of comparison moves, 4,440 undo each other. Hence the second trace is 24 × 4,440 / 324². [Standalone Lean enumeration](196/FourPoints.lean) checks both rows with denominators cleared. Its [axiom report](196/FourPoints.log) lists no axioms for any of the ten results. The [independent Python calculation](196/four_points.py) instead multiplies integer transition counts and prints [exact fractions](196/four_points.log).

The paper's [proof of the inequality](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/trace.tex#L22-L32) needs nonnegative eigenvalues to prevent cancellation. Lean [defines the comparison walk](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Fourier.lean#L23-L24), [forms the product of the adjoint with the original matrix](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Fourier.lean#L56-L59) and [proves positivity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Fourier.lean#L86-L91). It [identifies collisions with returns](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L33-L36) and [uses an upper bound for two successive walks](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L69-L73) in [Theorem 1.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L113-L118). Four labels suffice to test the wording of the inequality. They do not meet the [threshold for Theorem 1.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Definitions.lean#L57-L61).

## Even resting half the time does not make returns a mixing test

On five labels, take the same moves in the same order for both walks. They are the identity, *g* = (01)(234), its inverse, *c* = (01234), and its inverse. The moves generate all 120 permutations. Each walk rests half the time and otherwise moves every label. **Every particular nonempty ordered tuple of distinct labels has probability 1/2 of remaining fixed in both walks.**

Yet the chance that two independent moves agree depends on where they send the labels. For each starting label, square its probability of reaching each destination, then add over all starts and destinations. Lean's one-point test requires a total at most 2.

| Weights in the order above, out of 24 | Expected fixed labels | Total agreement score | Mixes one point? |
|---|---:|---:|---|
| 12, 5, 5, 1, 1 | 5/2 | 145/72 | No |
| 12, 3, 3, 3, 3 | 5/2 | 15/8 | Yes |

[Check all tuple lengths](196/lazy_walk.py) · [Output](196/lazy_walk.log). A second example with five equally likely moves in each walk gives scores 51/25 and 39/25 despite identical return probabilities at each point. See the [Lean proof](196/FixedPoints.lean), [Python check](196/walk_counts.py) and [transition counts](196/walk_counts.log).

**Suggested clarification for the overview.** Before counting fixed tuples, draw two independent copies of the walk and undo one after running the other. The eigenvalues and shuffle inequality below refer to that comparison.

[All examples and reproduction instructions](README.md)
