# Notes 166 and 167 · Which size is being bounded?

The two earlier findings concern different costs. We checked both against the numbered statements and the proofs that use them. Neither changes the stated lower bound.

## Note 167 · The pair fits the same budget

[Theorems 1.1 and 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/tex/intro.tex#L13-L25) use the number of equations **plus** the number of unknowns. The [formal pair bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Statements.lean#L30-L47) says that for a fixed program there is one ε > 0. For every grid side m ≥ 1 where its two acceptance answers differ, each run has some state with more than 2^(εm) active objects. The two times may be different. For a test correct on every genuine linear system, the answers differ at every m.

The [cube-root statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Statements.lean#L57-L66) asks for one system of size **at most** N. Could this be met only on a sparse sequence of budgets, on one answer, or by picking systems tiny compared with N? All three possibilities are ruled out by the pair bound.

Write C = 32p^18 as in the [construction and extraction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Theorems.lean#L31-L67). For each N ≥ C take the last m with Cm³ ≤ N. Then

> Cm³ ≤ N < C(m + 1)³ ≤ 8Cm³.

For **both** systems of this same pair, the size t satisfies m³ ≤ t ≤ Cm³. Hence N/(8C) < t ≤ N, and the active-object count on each exceeds 2 raised to ε times the cube root of N/(8C). One input is solvable and one is unsolvable. This uses the same ε throughout. The published extraction chooses the solvable member. No padding is needed for this conclusion. Requiring precisely N equations is a different statement addressed by the [separate padding argument](../../model-quantifiers/Sizes.md#from-at-most-to-exactly).

Two other possible loopholes were checked. The [run definitions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Definitions.lean#L176-L213) exclude any state after the first halt, even though the recurrence defining states continues. The memory lower bound on a distinguishing run asks for a single state, so the union of many small states cannot witness it. Also, [the polynomial-time comparison](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Gauss.lean#L103-L138) handles the relation-table representation and its extra zero rows and columns. The [separation proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Theorems.lean#L12-L28) uses genuine systems. Behavior on a malformed table cannot account for the separation.

## Note 166 · The initial state and the alphabet

[Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/intro.tex#L19-L30) is about **two-way deterministic** states. The [paper’s machine](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/relations.tex#L5-L9) and [Lean machine](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Definitions.lean#L48-L61) both start on the left marker and can reject by running forever. Only reaching acceptance after finitely many steps counts. The [formal bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Statements.lean#L15-L25) clears the factor of two, avoiding negative natural exponents at small h.

[The proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Main.lean#L25-L42) uses equality of the recognized language with the nonzero Boolean product test. The h-state **one-way nondeterministic** comparison [starts in all lanes](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Definitions.lean#L106-L121). Requiring one start changes that comparison to h + 1 in the unmarked model, as in [finding 80](../../model-quantifiers/Starts.md#the-exact-one-way-cost). It does not add a state to the deterministic machine in the lower bound. At h = 2 swap and rotation coincide. The theorem quantifies over sets containing the specified matrices. It never needs four different elements at that size.

We also rechecked the distinction between deleting the branching letter and replacing it. In the specified alphabet deleting it leaves only partial functions. With a replacement T = PU, where P is swap and U the original branching matrix, PT recovers U. Consequently the [generation argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Equations.lean#L40-L61) still applies. This identifies a limit on the informal necessity claim about a named letter.

## Reproduction

From the audit root run

```sh
sh audit-dec27/sizes167/replay.sh
```

[Scale.lean](Scale.lean) proves the integer bracket and its simultaneous application to two sizes and two given hardness predicates in Std. The cube-root conversion and identification of these predicates with the original theorem are written above. The [runner](replay.sh) also repeats the earlier [finite acceptance proof](../../model-quantifiers/Starts.lean), [letter tests](../../model-quantifiers/letters.py) and [size checks](../../model-quantifiers/sizes.py). In the [combined run](replay.log), eight of 1,048,576 two-state machines pass the selector tests and all eight have both states initial. The independent encoding test covers 16,682 small relation tables. These are finite checks. We inspected the upstream theorem proofs without rebuilding both projects.
