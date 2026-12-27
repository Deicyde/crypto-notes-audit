# Note 163 · All three examples in Appendix B.2 fail the literal zero-space test

**Charging at least one unit of space resolves the discrepancy for every named model.** We tested the three examples in [Appendix B.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/appendices.tex#L31-L33) with the actual Lean definitions of time and space. Under those definitions, none satisfies the displayed per-input cost formula if a zero factor is taken literally. The same holds for a RAM simulating itself. [Theorem 1.1 and its extensions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Statements.lean#L10-L37) survive. This is an independent check of [finding 103](../../v1-audit/163/README.md).

## The exact obstruction

The paper uses a single exponent k ≥ 1 for a model. Each program can have its own simulator and polylogarithmic factor p(n). With time T and space s, the simulator gets time T H and space H, where H = s^k p(n). The [formal clause](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/OtherModels.lean#L130-L136) uses (T+1) and (s+1) instead, and allows k = 0. We keep [the source’s definition of a polylogarithmic factor](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/LinearAlgebra/Definitions/Growth.lean#L15-L16) throughout.

[The checked criterion](Criterion.lean) gives an exact test for **any** [formal model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/RAM.lean#L10-L15). It satisfies the literal formula if and only if both conditions hold.

1. It satisfies Lean’s simulation clause.
2. For each program, if even one answering run has T = 0 or s = 0, all its answering runs give the same answer. This includes other inputs of any length and any cost. The program may leave some inputs unanswered.

For necessity, a zero factor forces zero simulator steps. In the [RAM semantics](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/RAM.lean#L65-L111), that means instruction zero is already a halt. It stays there on every input. For sufficiency, replace the simulator of each such program by a single halt with the required bit. This works even when both budgets vanish. For all remaining programs the budgets are positive on every required run.

Here is why positive budgets suffice. [Unit.lean](Unit.lean) shows that charging max(T,1) and max(s,1) gives exactly Lean’s class of simulable models. Each increased factor in Lean is at most twice the corresponding minimum charge. Multiply p by 2^(k+1) and use max(k,1) as exponent. This keeps every positive k unchanged. Conversely both minimum charges are bounded by the corresponding increased factors. Only [RAM budget monotonicity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Models/SimulatedByRAM.lean#L36-L46) is needed. No monotonicity is assumed for the source model. The argument works on each input, including the empty string.

## Four checked counterexamples to a literal reading

[Examples.lean](Examples.lean) constructs programs with opposite answers, one of which uses zero space. Even raising just the time charge to one cannot fix these cases.

| Model | Program and inputs | How space can be zero |
| --- | --- | --- |
| [Random-access Turing machine](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/OtherModels.lean#L36-L82) | Read the first bit and halt in one step on either bit followed by any common suffix. | There are no work tapes. The input head is free. |
| [Word RAM](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/OtherModels.lean#L84-L97) | Read packed word 1 and print it on the one-bit inputs 0 and 1 with κ = 1. | The [machine](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L70-L99) uses registers and never stores to memory. We check memory at every time, including after termination. |
| [Logarithmic-cost RAM](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/OtherModels.lean#L99-L128) | Read bit zero, branch on it, halt with its value. Any common suffix works. | On a zero first bit, every register has bit length zero throughout. Instruction costs are still positive. |
| [Ordinary RAM](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/RAM.lean#L77-L111) | The same two-step test. | On a zero first bit, no register is nonzero. |

What if only **space** is charged from one? The same criterion then tests only programs answering at time zero. Neither the Turing machine nor the word RAM can already have an answer at time zero. A logarithmic-cost RAM pays at least one for every step, and either RAM can give a zero-time answer only by halting immediately. In all four cases the space-only correction is therefore equivalent to the Lean simulation condition. This equivalence does not by itself supply a simulator.

For arbitrary abstract models, the time convention also matters. The last example in the Lean file gives a program free access to the first bit at time zero and charges one unit of space. It admits the formal simulation but fails when only space is charged from one. This is a test of the general definition, separate from the four machines.

## Effect on the lower bound

[The proof of the extension](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Main.lean#L69-L83) has distinct branches. For [Turing machines](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Models/TuringMachine.lean#L228-L240) and [word RAMs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Models/WordRAM.lean#L248-L260) it uses a [common step simulation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Models/Simulable.lean#L11-L20) and the [direct lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Main.lean#L32-L45). It never needs to deduce the per-input formula for these machines. For the [logarithmic-cost RAM](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Models/LogCostRAM.lean#L89-L100) and general transfer it uses the increased factors. A literal simulation would imply that hypothesis, so every model passing the literal test is still covered.

The [transfer lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Models/SimulatedByRAM.lean#L11-L34) reserves a small positive exponent for polylogarithmic overhead. For nonnegative c and positive ε with kε below both the available time and space margins, the factors of two above fit in the remaining margin for large n. The formal `OtherModels` conclusion asks for some positive space exponent for each model and c below the threshold. It does not package the full interval of exponents in the last sentence of Appendix B.2. The examples concern one sufficient simulation hypothesis. They give no fast low-space SAT algorithm.

## Reproduction

Use absolute paths for `SOURCE` and `AUDIT`. The source checkout must contain the pinned revision.

```sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake env sh "$AUDIT/audit-dec27/unit163/replay.sh" "$SOURCE"
```

The [extractor](extract.py) reads unmodified declarations from Git, including the four machine semantics, the simulation predicate, the polylogarithmic bound, the word machine and the RAM monotonicity proof. It selects just the Mathlib imports needed by these declarations and the checks. The [runner](replay.sh) rejects placeholders and warnings and compares [28 axiom reports](expected.log). The use of the results in the original lower-bound proofs was checked by reading the source. This replay does not build those proofs.
