# Note 162 · When can a program recover its input?

**Finding 18 affects the textbook program interface. The two main theorems survive this check.** We found exact conditions for two tasks at the original word width. One task is the single question that separated the machines in the [earlier review](../../theorem-impact/162/README.md). The other is to recover both length registers and any requested input cell. A program can sometimes answer the first question even though part of the input is invisible.

## The two tests

Let W(n) be the number of bits in a word on inputs of length n. Assume exactly the [textbook guard](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Definitions.lean#L120-L136), so W(n) ≥ 1 and n ≤ 2^W(n) at every length. Set m = W(0). A fixed program must handle all input lengths. The following conditions are necessary and sufficient.

| Layout | Decide whether n = 2^W(n) | Recover the two length words and one requested memory cell |
|---|---|---|
| One bit per word | W(2ᵐ) ≠ m | W(2ᵐ) ≠ m |
| Packed with a header | W(0) ≠ 1 or W(2) ≠ 1 | W(2) ≠ 1 |

When the condition holds, a deterministic program answers the length question in **8 steps** for bitwise input or **10 steps** for packed input. Both decision programs use an empty stream, exactly as in `ProgramDecides`. For the second task a single program takes **12 or 15 steps**, respectively. Its singleton stream supplies the requested address, reduced to a word. Every address must work on every input. The program gets no information about the input through that stream. These are upper bounds. Where a condition fails, even unlimited finite running time and different deadlines cannot help.

* **Bitwise.** A zero length word means either empty or full. Two hard-coded constants, 2ᵐ and 2^(m−1), tell a program whether its current width is m. After truncation, the first is strictly smaller than the second exactly at that width. If a full input can also have width m, the empty input and 2ᵐ zeros have identical [length and reads](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L69-L94). No program can separate them.
* **Packed.** At width at least two, the array length fits and distinguishes a zero header for the empty input from a wrapped header for a full one. At width one, the header occupies the first of two available addresses. On two-bit inputs the last bit is lost. The pair 00 and 01 requires different answers for the second data cell. The length test has a weaker obstruction. Empty and 00 collide only if both lengths use width one. When only length two uses width one among those lengths, the program can recognize that width by testing whether the constant 2 truncates to zero.

For example, choose W(2) = 1 and W(n) = floor(log₂ n) + 2 elsewhere, with log₂ 0 taken as zero. The packed program detects a full input even though it cannot see the last bit of 01. This difference between the tasks disappears as soon as W(0) ≤ W(2). The original specification imposes no monotonicity condition.

## Why the main theorems survive

The [paper’s Theorems 1.1 and 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/tex/intro.tex#L13-L27) cover a more general machine. [Definition 3.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/tex/model.tex#L25-L31) and its [formal counterpart](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Definitions.lean#L99-L113) give a fixed controller the original input and a query. The controller has to answer every such query in space proportional to the word width. The simulation assumes the width is space constructible. The lower bound allows subpolynomial widths even when they are uncomputable. Neither argument needs to reconstruct the input from a textbook program's array.

The [introductory computer](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/AnyOperations/Statement.lean#L52-L85) keeps the length in two registers and starts its data at address zero. Recombining the two registers as low + 2ʷ × high gives the exact length even at capacity. Reading bit i from cell floor(i/b) at offset i mod b recovers every bit for any block size 1 ≤ b ≤ w. Both layouts therefore preserve all inputs, including at width one. Printing register 1 already decides the length question in one instruction.

The [compiler](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/AnyOperations.lean#L24-L38) supplies both words and the memory directly. Its [theorem transfer](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/AnyOperations.lean#L47-L66) permits a constant factor in word width. The independent [textbook corollaries](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Corollaries.lean#L12-L43) start from a program that actually decides its language. A collision can rule out that premise. It cannot give a counterexample to the simulation, or a fast algorithm for the [diagonal language](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LowerBound.lean#L102-L130). The [upstream parity construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Examples.lean#L54-L74) also shows that the simulation has genuine instances.

## Evidence and reproduction

* [Start.lean](Start.lean) proves an inverse for the introductory initial state, including `Computer.run x 0`. The inverse is mathematical and carries no running-time guarantee.
* [Reader.lean](Reader.lean) proves the two cell readers, handles overflow at the final address, and rules out every alternative program when the corresponding condition fails. See `exact_criterion` and `bounded_iff`.
* [Saturation.lean](Saturation.lean) proves the introductory one-step decision, the textbook decision classification, the weaker condition W(0) ≤ W(2) under which both tasks agree, and the explicit exception. See `decide_iff`, `nondecreasing_at_two` and `strict_difference`.

Run from this directory with Lean 4.34.1 and Python 3.10 or later.

```sh
sh replay.sh /absolute/path/to/crypto-notes
python3 exhaustive.py > actual.log
diff -u exhaustive.log actual.log
```

The [replay](replay.sh) compiles the original shared machines and regenerates the earlier definition extraction from the pinned source. It compares the extraction byte for byte, rechecks the 12 previous axiom reports and compares [24 new reports](expected.log). The [extraction](../../theorem-impact/162/Prefix.lean.in) uses standard-library equivalents for sets, function update, ceiling division and little-endian bit packing. The proof of the two main theorems and the compiler were inspected in source. This run does not rebuild those Mathlib modules or prove equivalence of arbitrary instruction sets.

An [independent enumeration](exhaustive.py) groups inputs by width, observable array length and all observable reads. Of 108 legal width schedules for lengths 0 to 8 and widths 1 to 3, [42 preserve both answers in bitwise mode](exhaustive.log). In packed mode 96 preserve the length verdict and 72 preserve the full initial data. The enumeration covered all 511 strings for each schedule and layout. The computation checks the finite information available to a program. The Lean constructions prove the time bounds and the unrestricted claims.
