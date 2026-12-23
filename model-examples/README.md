# Five discrepancies illustrated by small examples

The strongest example concerns an inequality in the explanation of note 196. A four-point walk reverses it if we use the original walk throughout. The paper explicitly changes walks, and the calculation works with that change. The second example shows exactly how a disclosed choice changes the output of a function used in a main proof.

| Note | What the example establishes | Scope |
|---|---|---|
| [196 · Which walk?](Walk.md) | The original walk gives 4/3 > 8/9. Comparing independent draws gives 740/729 ≤ 104/81. | Missing distinction in the overview |
| [176 · Reading loops twice](Loops.md) | One changed lookup makes two selected equations consistent. Deleting the loop terms hides the difference. | Disclosed construction in Theorem 1.2 |
| [148 · List lengths](Domains.md#note-148) | Two ways of extending the same seven-entry lists yield opposite promised answers. | Input domain |
| [155 · Minimum program size](Domains.md#note-155) | Five definitions give zero when no program exists on an infinite set of input bits. | Missing qualifier in a comment |
| [207 · Counting in binary](Domains.md#note-207) | One binary polynomial can compute a digit. Two are needed to encode all four residues in the example. | Wording in the overview |

These examples do not disprove any main theorem. The next two checks describe behavior allowed by the statements and are excluded from the finding count.

## Note 156 · Declared witness width

The [QMA witness condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Definitions/QMA.lean#L11-L21) checks that every available qubit beyond the declared witness width starts at zero. If the circuit has *n* qubits, the condition is identical for declarations *m* and min(*m*, *n*). In particular, on a one-qubit circuit, declaring 1 or 1,000 witness qubits allows the same states. Both declarations give access to one physical qubit.

[Lean](156/WitnessWidth.lean) proves the equivalence for arbitrary state support. [Output](156/WitnessWidth.log). The [actual construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/LargerClasses/Quantum.lean#L84-L92) allocates the witness width plus workspace.

## Note 170 · Repeating a rule changes a proof constant

An inference can use [any rule in the list](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/ProofSystem.lean#L100-L130). Repeating a rule adds no inference. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/rank.tex#L131-L152) allows a bound *R* on the size of each rule and the special axiom, then uses *C* = *R* + 8. The Lean proof [sums the entire list and adds 23](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/SmallRank/Lines.lean#L15-L18), then [uses *C* = 6*R* + 6](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/SmallRank.lean#L42-L46). The [authors disclose](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/README.md#L49-L52) both the different formula and a degree change.

Take the rule that infers *x* from *x*, of size two, as the only ordinary rule. No completeness claim is needed. [Lean](170/RuleCopies.lean) checks that repetitions preserve the membership test for every inference and increase the chosen constant by six times the total size of the extra copies.

| Copies | Paper choice of C | Lean proof's C | First s passing the numerical comparison with Lean's choices |
|---:|---:|---:|---:|
| 1 | 31 | 156 | 58 |
| 1,024 | 31 | 12,432 | 65 |

The [Python calculation](170/rule_copies.py) uses the [upstream size comparison](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/code/check_examples.py#L98-L115) for the functional pigeonhole principle with *p* = 2, *d* = 3 and *a* = 1. The Lean proof's degree parameter is 2, from [locality 1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds/Pigeons.lean#L35-L37) and the [factor of two](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds/Locality.lean#L91-L93). With the paper's degree 1 and *C* = 31, both rows first pass at *s* = 54. With Lean's choices, raising *s* from 58 to 65 multiplies the number of holes *n* = (7 × 4ˢ)⁶ at that threshold by 2⁸⁴. [Exact results](170/rule_copies.log).

[Theorem 11.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Statements.lean#L93-L96) only requires some positive *C*. Its [proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds.lean#L22-L29) uses the constant above. The numerical change concerns that particular choice. The proof system and best achievable bound remain unchanged.

## Reproduction

Use Git, Python 3.11 or newer with assertions enabled, and Lean 4.34.1 through elan. The eight standalone Lean files use `Std`. They verify the examples and their arithmetic independently. They do not rebuild the upstream Mathlib projects. The six Python scripts use the standard library. Some also check relevant source fragments. Each report links to the precise upstream definitions needed to connect the checks to the claims.

From this directory, with a clean [upstream checkout](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) at the pinned commit, run

```sh
shasum -a 256 -c SHA256SUMS.txt
sh run.sh /path/to/crypto-notes
```

The [runner](run.sh) checks the source revision and tracked note files, runs each program and compares its output with the corresponding log. A successful run prints 14 matches. The same commands work in the extracted archive.
