# Note 146 · Does the circuit bound cover odd input lengths?

**Yes.** [Theorem 1.1][main] covers every positive length, while the stated [probabilistic sign-rank theorem][sign] covers only even lengths. In the original Lean circuit model, the two conclusions of Theorem 1.1 are each equivalent to their restriction to even lengths. Choosing the fixed bits correctly matters even for a one-gate circuit that gets more than 51% right.

The [paper][cut] fixes one coordinate of each input and complements the output if both fixed bits are one. The [upstream Lean proof][trade] instead calls an [internal sign-rank bound][internal] for all lengths. The [earlier independent reduction](../../v1-audit/146/Review.md) also relies on that bound. The [new Lean check](Slice.lean) verifies the paper's route across the parity change directly, without either sign-rank result. This is a check of the reduction step. It leaves the even-length lower bound to the source.

## A one-gate control

Write the inputs as $(a,x,y)$ and $(b,u,v)$. The gate fires if

$$
-a-2x+y-b+u+v \ge -1 .
$$

The [pinned definition][model] counts this as a circuit of size one with no hidden gates. The [enumeration](check.py) tests all 64 pairs against $ab+xu+yv$ modulo two. The following counts are out of 16 in each row. The last three columns compare with the **shorter** target $xu+yv$ modulo two.

| Fixed bits | Correct on original target | Keep output | Correct complement when needed | Negate coefficients and threshold when needed |
| --- | ---: | ---: | ---: | ---: |
| 00 | 7 | 7 | 7 | 7 |
| 01 | 8 | 8 | 8 | 8 |
| 10 | 8 | 8 | 8 | 8 |
| 11 | 10 | 6 | 10 | 6 |

Full agreement is $33/64$. Only the last row preserves it. There the restricted test is $z\ge1$ with $z=-2x+y+u+v$. Its complement is $z\le0$ because these scores are integers. Negating the weights and threshold while retaining the gate’s inclusive comparator gives $-z\ge-1$, or $z\le1$. It errs at four ties. These are controls on two tempting shortcuts. The paper requires the actual Boolean complement.

## What the Lean check proves

* [Restriction and complementation](Slice.lean#L23-L104) preserve all hidden gates and direct output wires that remain after fixing the input bits. Subtract the fixed contributions from each threshold. For real scores with at least one losing input, take the largest losing score $r$ on the finite Boolean cube. Negate all weights and use threshold $-r$. If the gate always fires, replace it by a constant false gate. Either way, the output is still a single gate.
* [Accuracy](Slice.lean#L105-L176) uses the source's uniform `fraction` and Boolean `innerProduct` directly. Partition the pair of strings by the first coordinate of each, equivalent to using the last coordinate after reindexing. Each part has weight $1/4$. On each part a circuit of exactly the original size realizes the conditional agreement on the shorter target. One of these four circuits does at least as well as the original. The choice can depend on the circuit.
* [Uniform tradeoff](Slice.lean#L178-L260) proves `CircuitTradeoff ↔ EvenCase` for the [source predicate][statements]. For $n\ge2$ the selected even length $k$ satisfies $k\le n\le 2k$. The same advantage $\alpha$ works. Both size logarithms are nondecreasing in length. The constant $c$ from even lengths gives $\min(1,c/2)$ for all lengths, independently of $n$, $\alpha$ and the circuit. At length one the product of the factors on the left of the paper's inequality is at least one since size is positive and feasible advantage is at most $1/2$.
* [Fixed advantage](Slice.lean#L262-L294) separately proves `InnerProductIsHard ↔ EvenHard`. After fixing $\alpha$, an even-length bound with exponent $c k^{1/12}$ from length $t$ gives exponent $(c/2)n^{1/12}$ from length $t+2$, since $k\ge n-1$. This retains the order of quantifiers used in the [two exported conclusions][exports].

## Replay

Use Lean 4.34.1, Python 3.10+ and absolute checkout paths.

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build ThresholdCircuits.Statements Shared.Probability.Uniform
lake env sh "$AUDIT/audit-dec27/main146/replay.sh" "$SOURCE"
~~~

[The runner](replay.sh) verifies the source pin and tracked Lean paths, checks for proof placeholders, compiles with warnings as errors, and compares ten [dependency reports](expected.log) and the [finite counts](check.log). [Verified output](verified.log) combines the two. The audit used cached dependencies, including the original `ThresholdCircuits.Definitions`, and compiled the original `ThresholdCircuits.Statements`. It did not rebuild the network or polynomial existence proofs. The finite control is an independent Python calculation.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/tex/intro.tex#L5-L19
[sign]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/tex/threshold.tex#L3-L10
[cut]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/tex/threshold.tex#L119-L124
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/Definitions.lean#L20-L55
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/Statements.lean#L24-L36
[internal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/SignRank.lean#L45-L49
[trade]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/Circuits.lean#L70-L101
[exports]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/Main.lean#L71-L77
