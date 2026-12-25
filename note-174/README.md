# Note 174 · Which input length controls proof search?

**No algorithm on the paper’s formalized tape can meet even the output-length condition of Theorem 11.7 in time bounded only by the input’s literal count if variable names are unrestricted.** This holds for unary and binary names. The formal theorem uses all encoded input bits when measuring time. It survives this test.

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/lifting.tex#L107-L125) defines the length of a formula as its number of literal occurrences. A literal is one occurrence of a variable or its negation. The theorem promises a polynomial-time transformation of F to an unsatisfiable formula Φ, with at least as many literal occurrences as F. It also relates the shortest proofs for Φ to whether F can be satisfied. The paper does not explicitly impose a literal-count-only tape budget on inputs with arbitrary names.

[Lean keeps the two counts separate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Statements.lean#L115-L150). The length comparison and proof bounds use literal counts. [The running time](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/PolyTime.lean#L19-L25) includes every bit of the unary names. Three checks show why this matters.

## 1. A lower bound for every algorithm

Suppose a machine gets a budget of T(L) steps when there are L literal occurrences. Pick a formula with m ≥ 1 clauses. Each contains three different positive variables. Let t = T(3m).

1. Use a first clause with a variable name longer than t bits. For example, start with the clause containing variables k, 0 and 1, with k large enough. Increase k by one on each subsequent clause. All clauses are distinct, and setting every variable to true satisfies the formula.
2. Make a second formula by adding t more clauses in the same way. The two tapes agree through the entire first clause. The input head moves at most one cell per step. A machine that halts within t steps on the shorter formula therefore halts with the same output on the longer one.
3. The machine writes at most one bit per step. It has written at most t bits, but the longer formula needs at least 3(m + t) output literals. Each costs at least one bit. This is impossible even if the longer formula has a much larger deadline.

[RawTape.lean](RawTape.lean) checks the input-head bound, equality of runs on the shared prefix, permanence of halting, and the size contradiction against the [original machine](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/TuringMachine.lean#L42-L76). The proof allows **any** function T, even one that decreases at some lengths, and any finite cutoff below which the machine has no obligations. It only uses the length requirement.

## 2. What the selected transformation writes

A single clause on variables 0, 1 and 2³¹ takes 93 bits in the shared binary format. Applying the construction with those indices forces at least 2²⁵⁸ output literals. The same clause already uses over four billion bits under the actual unary convention. [The calculation and its source assumptions](ProofSearch174.md) cover satisfiable and unsatisfiable families and give a normalization that preserves width, satisfiability and literal count.

## 3. What a proof writer must print

[The separate proof-output check](Counterarguments.md) fixes both the number of literals at 24 and an upper bound of 15 on the shortest proof's line count. Every valid proof still has to print an arbitrarily long name. This tests the budget used by the separate automation statements. A proof format with references to axioms by number would need its own analysis.

## 4. What a proof writer must read

[Four unit clauses](../note-174-automation/README.md) can force a machine to read almost the entire tape even though a shortest proof takes just 21 bits. The follow-up gives exact minima, separates input cost from proof cost and verifies the result for normalized formulas.

## What follows

The interpretation with an unrestricted tape and a time budget depending only on literal count is false. Dense numbering before input, or charging for reading and normalizing the input, avoids the obstruction. The authors choose the latter cost convention. The downstream reduction starts from an encoding of polynomial bit length. The paper's hardness result and its main theorem on random formulas are unaffected.

## Reproduction

With Git, Python 3 and Lean 4.34.1 available, run from the audit repository root.

```sh
sh note-174/replay.sh /path/to/crypto-notes
```

The [replay script](replay.sh) reads upstream commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`, regenerates the extracted definitions in a temporary directory and compares the files and axiom logs. [Map size](ProofSearch174.log), [machine bound](RawTape.log) and [proof output](ProofOutput174.log) passed. The checks specialize the shared tree encodings by hand. The two upstream inequalities used to bound the selected transformation were verified by reading their proofs. The general machine bound and proof-output argument are independent of those inequalities. These are standalone checks. They do not rebuild the full upstream project.
