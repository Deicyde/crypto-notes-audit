# Findings 62–65 · What changes in the proofs?

This pass tests the four discrepancies against the actual constructions in [revision a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). **The main conclusions survive.** The checks below locate failures of stronger interpretations and give quantitative bounds under the authors’ own assumptions.

## 62 · A shift that cannot work in both directions

The [four-point obstruction](Shift.md) rules out a single polynomial satisfying the two shifts in the indicated variables from level three onward. An invalid substitution makes a degree-zero answer appear to have degree 63, above the allowed 16. Lean changes the polynomial separately for each direction.

Three calculations give **12,489 independent solutions** at the first noncommuting level. For the original matrix over the 64-element field this improves the upper bound for its congruence-chain limit from 289 to **195.140625**. The exact limit remains unknown from these checks. The report distinguishes that matrix from the sixfold expansion used later in the proof.

## 63 · How large can the omitted terms be?

A [walk satisfying the theorem's hypotheses](Levels.md) has a first omitted term larger than 99,999,999. After the comparison walk is squared, all the omitted terms together contribute less than 1/n¹⁰⁰⁰⁰⁰ to the trace used in the proof. We also give a nearly sharp bound on the maximum collision score after doubling. It is strictly larger than 1+r/t² but at most 1+r/t²+1/n²⁰⁰⁰, with r the target tuple length and t the initial length.

## 64 · Identical shuffle statistics can conceal opposite behavior

[Two walks](Walk.md) use the same possible moves and have identical probabilities of each fixed set and cycle type. Every expected one-step shuffle count agrees. At n = 2²⁸ the two-step collision score is at most **1+1/n** for one and above **2^780,260,371** for the other. The theorem requires both inputs to pass a mixing test. The second walk fails that test. The proof forms a comparison using independent draws, which retains information the raw counts lose.

## 65 · Deleting a loop can reverse almost every answer in a selected family

For [20 selected equations](Ports.md), deleting loops changes **1,048,320 of 1,048,576** answers as the targets vary. On uniformly random input bits for the same side and address size the probability of disagreement is at most **2⁻²²⁶⁰**. Both circuit problems retain the same worst-case lower bound.

The related numbered CNF has exactly the same number of false clauses as its crossing-only version on every corresponding assignment. This identity extends the quadratic refutation result for the three stronger rules to the actual printed family.

## Reproduction

Use Python 3.11 or later, Bash and Lean 4.34.1 through elan. From this directory run

```sh
bash check.sh
```

The [runner](check.sh) verifies the [checksums](SHA256SUMS.txt), runs four standalone Lean files and ten Python programs, and compares their output with the logs below. The source checkout is unnecessary for these independent tests.

| Finding | Lean output | Exact calculation logs |
|---|---|---|
| 62 | [Shift obstruction](ShiftCheck.log) | [Translations](shifts.log), [coefficient rank](surface.log), [intersection rank](intersection.log), [extension to axes](axes.log) |
| 63 | [Bounds](Levels.log) | [Levels](level_checks.log), [signed perturbation](parity.log) |
| 64 | [Trace inequalities](TraceGap.log) | [Small groups](same_traces.log), [large parameters](concentration.log) |
| 65 | [Parity identities](FalseCount.log) | [Equation ranks](port_rank.log), [clause counts](cnf.log) |

The general proofs, limit comparisons and implications for the main theorems are written arguments. The independent Lean files check selected steps. The upstream Mathlib projects were not rebuilt. The large permutation examples use exact inequalities, with no claim to have enumerated those groups.
