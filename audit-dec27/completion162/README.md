# Note 162 · The valid run, unused memory and the two interpolated words

**The program’s answer survives all three convention changes.** [Finding 98](../../v1-audit/162/README.md) exhibits a genuine difference during an intermediate sum. We checked the actual simulation proof, reconstructed the difference on every coordinate of the two new words and tested a simultaneous change of the three conventions on the original machine semantics. The [introductory upper and lower bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/tex/intro.tex#L13-L27) require the same answer within the same time. They do not require identical intermediate sums.

## Changing just the next-state map

Fix a [script](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Programs/Scripts.lean#L42-L60), input, positive short width w and [sufficient register bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Programs/Processor.lean#L26-L39) N. Let the [compiled machine](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Programs/Packing.lean#L19-L50) have width W = (N+4)Nw. Replace its next-state map by **any** function agreeing on packed bounded processors with a zero-extended w-bit read word. We verified in [Completion.lean](Completion.lean) that at every time

* all W bits of the state agree,
* all memory cells agree, including cells outside the original range,
* the first halt and output agree for every deadline.

Indeed the [source invariant](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Programs/Packing.lean#L95-L132) puts the real state and read word in that domain. Induction now gives the same new state, hence exactly the same write. Equal answers on the actual sequence of queries would already suffice. This includes the completion that returns zero for an out-of-bounds program counter, a failed repacking check or an unpadded read word.

For the five instructions in finding 98, the counter can never reach the inconsistent word 1835008. Its encoded counter is seven and its halt bit is zero. The original map sets its halt bit when called with a zero read, whereas the checked zero completion gives zero. The Lean check proves this for **every** five-instruction script meeting the bound with N = 9 and w = 2.

## Changing all three conventions at once

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/tex/model.tex#L25-L31) initializes unused cells to zero, uses an address outside the short range when no write is needed and returns zero on invalid encodings. The Lean machine initializes via the low address bits, [repeats the preceding write](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Programs/Processor.lean#L40-L61) and decodes arbitrary words. The write maps see only the new state. Its address and data fields alone need not distinguish a store instruction from a step that reuses them.

[Sentinel.lean](Sentinel.lean) reserves one register field as a bit indicating that the preceding instruction was a store. If all live registers and counters are below m, use N = m+1. Clear the bit before the processor executes its next instruction, including before it reads any register. The encoding test repacks the decoded fields, checks the program counter and restricts the indicator to zero or one.

For a real store the new machine writes the usual padded word. Otherwise it writes zero to address 2^w. That address fits the long word and differs from every padded short address. By induction the register fields after clearing the indicator, the halt and output bits, and all padded memory cells agree with the script at every step. The full memories can now differ. Both conventions give exactly the same first-halt test for every deadline.

In the [actual instruction translation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/AnyOperations.lean#L17-L39), the example becomes a load into register 0, three stores and a print of register 1. The two register initializers are the low and high length words. The script already fits m = 8, so this version uses N = 9 and W = 234 as before. On the four-bit input the high word is 1. The five-step proof works with any low word and memory initializer once the high word is 1.

This is one choice of valid encodings. We do not identify it with any uniquely prescribed encoding in the paper.

## Checking all 468 output coordinates of the inner block

This comparison changes **only** the next-state map, using the original encoding throughout. The two new words are those in the [extension formula](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Polynomials.lean#L63-L103), before applying the sign of the enclosing sum. [The earlier computation](../../v1-audit/162/README.md#where-the-simulator-encounters-the-difference) identifies the last history entry as the vector of state 2 plus c times the vector of state 6. On this line, bit 19 is fixed at one. Bits 0, 1, 18, 20, 72 and 90 may vary. Every other bit is fixed at zero.

[The independent count](coordinates.py) uses the 64 assignments to those six bits. Each contributes the product of its six linear factors from the [equality test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Polynomials.lean#L48-L61). These weights sum to one as integer polynomials. Every candidate writes zero at address zero and reads there, so the last history write forces the first guessed read to zero. The next state again writes zero there and reads there, even if it is the all-zero fallback. This forces the second read to zero. Thus evaluating two ordinary steps for each candidate accounts for every contributing guess.

Only seven bit positions change in each new word. All fourteen difference polynomials have degree at most three and zero constant term. In particular the first halt bit differs by c−c² and the second by c−c³. Over the field with 2819 elements, the first difference is nonzero in 2817 of the 2818 nonzero rounds. The second is nonzero in 2816. The [coefficient log](coordinates.log) lists every change. All 468 coordinate differences sum to zero, also directly checked modulo 2819.

The cancellation follows without round-by-round evaluation as well. Multiplication by two permutes the nonzero scalars. Thus the sum of their jth powers equals 2^j times itself. For j = 1, 2, 3 the factor 2^j−1 is invertible modulo 2819. The [general source argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Correctness.lean#L140-L154) uses a degree bound to recover the correct history separately for each machine.

## What this verifies about Theorems 1.1 and 1.2

The source proves a [uniform controller](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Programs/Packing.lean#L182-L210) for its own total maps. Both [language transfers](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/AnyOperations.lean#L47-L66) use only a constant width factor and preservation of answers. [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/AnyOperations/Statement.lean#L95-L103) also assumes space-constructible width. The lower bound uses the subpolynomial width condition. The comparisons above preserve the time and the decision predicate. They give no space bound on an arbitrary replacement map. The explicit alternative uses a constant number of fields per fixed script, padding tests, a repacking comparison and a fixed sentinel. Its linear-space implementation is a written observation. We have not mechanized its controller or rebuilt the complexity theorems.

## Reproduction and scope

Use absolute paths to both checkouts. The source repository must contain the pinned commit.

```sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake env sh "$AUDIT/audit-dec27/completion162/replay.sh" "$SOURCE"
```

The [extractor](extract.py) reads the original machine, packing, script and processor declarations and the simulation proofs from Git. It narrows the Mathlib imports and omits the default tactic on the `Formula.computes` field, leaving its full proof obligation in place. It replaces the audit file’s upstream import by those declarations. The [runner](replay.sh) checks the extracted source with the two local proofs, rejects placeholders and warnings and compares [20 axiom reports](expected.log). It then reproduces the separate integer polynomial calculation. The placement of the interpolation argument in the full algorithm and its two forced zero reads are written checks, outside the Lean reconstruction.
