# Note 160 · Five steps at one word width, no polynomial time at the other

Two nondecreasing rules for word width differ by **at most one bit**, and only at some powers of two. With the narrower rule, a fixed five-instruction program solves a particular yes/no problem. With the ordinary rule, no polynomial-time program solves it. Both rules are computable. The narrower rule is expensive to prepare, and the five instructions receive that choice for free.

This tests the scope of [finding 73](../note-160/README.md). The [introduction][intro] summarizes a lower bound for quantified Boolean formulas (QBF). It mentions how quickly the width is computed, leaving a separate condition about input packing implicit. The [numbered theorem][paper] and [Lean statements][spec] both include the two conditions. We checked the effect of dropping them separately for the two conclusions.

| Statement | Change tested | Lean result |
|---|---|---|
| 10.3(a), simulation for arbitrary languages | Remove the time limit on computing how many input bits go in each cell. Keep the time limits on width and runtime. | **False after the change.** A computable packing can defeat every proposed exponent even at constant RAM time. [Proof](Processor.lean#L60-L92) |
| 10.3(b), lower bound for QBF | Remove the requirements to compute both width and packing. Allow an arbitrary answer outside a family of closed formulas. | **Still true.** The fraction of bits that can vary at each permitted length even tends to zero. [Proof](Thin.lean#L82-L96) |
| Textbook word RAM, QBF corollary | Keep one bit per cell and remove the width computation requirement. | **Still true** for the same family with no random words. [Proof](Thin.lean#L98-L117) |

These are extensions of the audit. Neither numbered theorem is refuted. In particular, the missing detail in the introduction does not invalidate its QBF conclusion. The arbitrary-language counterexample cannot serve as a QBF solver.

## How a program can use fewer bits to do more

Let n be the input length and let W(n) = 2⌊log₂ n⌋ + 2, with W(0) = 2. Our second rule V(n) normally equals W(n). Only at lengths 2, 4, 8, 16, … may it use W(n) − 1 instead. Both [rules](Dyadic.lean#L15-L74) are nondecreasing, and V(n) is always at least two. A yes answer means the chosen width is odd.

The [program](WidthProgram.lean#L15-L43) has no instruction for asking what the width is. It needs no input reads, random words or data memory.

1. Load 1 into register 0.
2. Subtract it from the zero in register 1. At width w the result wraps around to 2ʷ − 1.
3. Load 3 into register 1.
4. Compute the remainder of the first result modulo 3.
5. Print the remainder.

For even w the remainder is 0. For odd w it is 1, because 2 is congruent to −1 modulo 3. The arithmetic is elementary. All the computational difficulty lies in which powers of two get the narrower word.

## How the lengths are chosen

At n = 2ᵈ with d positive, count the trailing zero bits of d to get a machine number i. Simulate that alternating machine on every n-bit string up to a finite cutoff of (n+1)ⁿ⁺¹ steps per branch. Choose the opposite of the majority answer, choosing false on a tie. Lower the width by one exactly when this choice is true. Every machine appears at arbitrarily large lengths because d can be any odd multiple of 2ⁱ.

The rule is executable, though extremely expensive. One fixed language is chosen before considering any proposed solver. Every polynomial-time alternating machine gets at least half the strings wrong on its own infinite sequence of lengths. [Dyadic.errors](Dyadic.lean#L84-L104) proves the stronger statement for running times bounded by cT(n)+c when T(n) is eventually at most (n+1)ⁿ.

[Separation.lean](Separation.lean#L16-L63) then uses the paper's actual simulation for an identity reduction. A polynomial-time textbook program with any linearly constructible subpolynomial width would yield a polynomial-time alternating machine. The proof permits the full width increase in [the upstream translation][textbook]. This rules out all those programs, including every one at W, even though W never provides fewer bits than V.

The same construction tests packing alone. Fix the ordinary width W and pack V input bits into each word. Except possibly at powers of two, the packing count equals the full word width. The [uniform processor](Processor.lean#L18-L45) starts with that packing count and never changes state. Its low bit answers immediately. [The exact bound in 10.3(a) fails for every exponent](Dyadic.lean#L123-L177). The required input-fit condition holds at every length.

## Further checks

* [A second executable rule](Effective.md) uses just one or two bits per cell. For each candidate machine the bad lengths now include the tail of an arithmetic progression. Half is the best uniform error guarantee. A separate proof checks the cost of constructing the rule using the actual input and output encodings.
* [Why QBF is different](QBF.md) gives the precise promise, the deadline and the proof that even uncomputable choices of both layout parameters cannot evade the lower bound. It also supplies an exact-length version of the reduction related to [finding 47](../scope-checks/README.md#note-160).

## Reproduction

Start at the root of a clean upstream checkout at [a9d52cd52f439085d5bcb306a8c318cd258878e9][pin]. Use Lean 4.34.1 and set AUDIT to the absolute path of this audit repository.

```sh
SOURCE="$PWD"
cd notes/000017-index-of-encryption-and-complexity-notes
lake exe cache get
lake build SizeDepth.RAM.Textbook SizeDepth.RAM.Speedup
lake env sh "$AUDIT/note-160-layout/replay.sh" "$SOURCE"
```

The [runner](replay.sh) builds 16 files in a temporary directory and compares [92 axiom reports and two evaluation results](expected.log). With the pinned dependencies already compiled, you can set LEAN_PATH and invoke the script directly. The checks import the upstream modules. No substitute machine definitions or assumed versions of the main theorems are used.

[pin]: https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/intro.tex#L34-L44
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L22-L39
[spec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Statements.lean#L44-L68
[textbook]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Textbook.lean#L15-L26
