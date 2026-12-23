# Note 162 · How much of the input can a word RAM see?

At [upstream a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space), **one instruction suffices in the paper’s introductory model for a language that no program can decide at the same width in either library format**. This sharpens [finding 18](../../follow-up/Further-review.md#1-note-162-allows-a-program-to-lose-part-of-its-input). Theorems 1.1 and 1.2 survive. Neither asserts that the two machines are interchangeable at exactly the same width.

## One test with different answers

Fix an integer m ≥ 1. Use width m through length 2ᵐ, then floor(log₂ n) + 1 thereafter. Ask whether the input has length exactly 2ᵐ. This schedule meets the numerical guard at every length and is logarithmic for fixed m. It is space constructible. Count up to 2ᵐ + 1 in finite control. Output m on the short branch, otherwise rewind to use the ordinary log-width algorithm (`lean/RamSpace/Background/Numerals.lean:52–55`). The schedule eventually equals that ordinary width, so it also meets the subpolynomial hypothesis of Theorem 1.2. The constructibility and asymptotic arguments are by hand.

* In the introduction’s model, register 1 starts at the high word of the length. It is 1 exactly at the chosen length. The fixed program `[.print 1]` decides the language in one step in both layouts, without any custom operation. See `lean/RamSpace/AnyOperations/Statement.lean:45–67,71–85`.
* In the bitwise library layout, the empty string and 2ᵐ zeros both read as length zero and return zero at every address. At m = 1 the packed arrays for empty and 00 are `[0]` and `[2,0,0]`. Both read as length 1, with zeros at addresses 0 and 1. The runs can have **different** deadlines. After either halts, its state is frozen. Comparing both at the sum of their deadlines rules out opposite answers. See `lean/RamSpace/Definitions.lean:120–136` and shared `Complexity/Definitions/WordRAM.lean:69–94`.
* With width w + 1, a six-instruction program in either format reads the exact length, compares it to 2ᵐ by XOR and prints whether the result is zero. This repair is specific to the test.

## How far it extends

[The Lean check](WidthSeparation.lean) proves the guard, one-step program and impossibility at any time (lines 140–243), packed injectivity at w ≥ 2 (251–335), all possible unequal bitwise pairs (337–390), and the six-step repair (396–436). The bitwise example works at arbitrarily large lengths by changing m. For one fixed schedule the only possible common-width bitwise collision is empty versus a string of `2^w(0)` zeros. At w ≥ 2 packed arrays fit in the address space even at n = 2ʷ. The header can wrap to zero, but the array length distinguishes this case from an empty input. Neither format suffers an infinite family of these collisions at one fixed schedule.

## Which theorem sees which machine?

Sources below are relative to `notes/000162-ram-time-in-less-space`. Lean paths are relative to `lean/RamSpace`.

| Statement | Actual quantifiers and effect |
|---|---|
| Theorems 1.1 and 1.2, `tex/intro.tex:13–17,25–27`, `tex/model.tex:25–31` | Definition 3.3’s general RAM receives the original input alongside a query. One fixed controller must answer every map query on every input in O(w) space. It has at least two bits per word. `Definitions.lean:72–79,96–113` takes the first halt among steps 1 through t. |
| Simulation, `Statements.lean:16–25` | For every RAM, language and time function, space constructibility of its width and a decision on every input imply the upper bound. `Languages.lean:71–86` uses the uniform controller and allows constant-factor widening. `Estimates.lean:105–110` retains an additive constant, including at t = w = 1. |
| Lower bound, `Statements.lean:52–56` | There exists one language in linear space defeating every eligible RAM, time function and positive ε. The width may be noncomputable. `LowerBound.lean:85–100,102–130` reconstructs all map answers and pads a description including the actual width to the target length. `Estimates.lean:199–204` rules out the fast regime eventually. The test language here is deliberately easy. |
| Introduction’s program, `AnyOperations/Statement.lean:91–103` | Each computer maps to a general RAM with one constant widening factor for all lengths. `AnyOperations.lean:24–37,47–66` preserves both length words and proves the theorems for this model independently of the library wrapper. |
| Library programs, `Statements.lean:66–87` | For each program and layout there is one factor, then for each width, language and time **if** `ProgramDecides` holds there exists a general RAM preserving verdict and time. The conversion only goes this way. `Programs.lean:15–20,53–59` reproduces the modular reads. `Programs/Packing.lean:198–210` supplies the wider uniform controller. `Corollaries.lean:12–16,38–43` transfers the results. The separate logarithmic-width machine uses strictly enough bits by `Corollaries.lean:18–36` and shared `Complexity/Definitions/WordMachine.lean:25–39`. |

## Reproduction and limits

Run `bash replay.sh /path/to/crypto-notes /path/to/crypto-notes-audit`. It compiles the unmodified upstream Turing and word machines and the audit’s prior `follow-up/RamChecks.lean`, extracts the upstream definitions, compares the assembled source to this copy, then checks it with Lean 4.34.1. [The log](check.log) shows only the ordinary three Lean axioms. The extraction uses Std equivalents for sets, function update, ceiling division and little-endian bit packing as listed in `Prefix.lean.in`. I did not rebuild Mathlib or the whole note. A possible next strengthening is to verify the adapters and finite changes of a space-constructible width in the original Mathlib project. There is no demonstrated error in either main theorem.
