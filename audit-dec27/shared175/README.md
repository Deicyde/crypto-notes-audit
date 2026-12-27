# Note 175 · Exactly when does the named statement allow an extra answer?

**Only a contradiction in the supplied list can create a difference.** Even then, the difference occurs precisely for a side that has a solution under the first value given for each name. The paper’s [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/tex/intro.tex#L13-L15) gives a single assignment. Its [formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Statements.lean#L13-L21) and its proof agree on every such input. This narrows [finding 104](../../v1-audit/175/README.md) to the separate named corollary.

## The exact test

Call a list consistent when repeated names always carry the same bit. Write S for the claim that the chosen formula has a satisfying assignment which respects the **first** bit for every supplied name.

| Condition on a proposed answer | Equivalent test |
| --- | --- |
| [Conclusion with named variables](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Sanity.lean#L208-L214) | If the list is consistent, S is false. |
| [Internal requirement on the machine’s answer](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Interpolation.lean#L59-L68) for the [actual numbering](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Sanity.lean#L215-L224) | S is false. |

The table compares the correctness requirements. Both still require a machine to output a side within the stated time. The first row requires that no satisfying assignment extend *every* pair. On contradictory input no assignment can do that. For the second row, the [numbering](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Refutations/Renumbering.lean#L34-L41) sends every name to its first index. All supplied bits occupy their own slots, including duplicates, but formula occurrences read only the first slot for the name. The remaining slots list the [formula variables](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Refutations/Equations.lean#L19-L22). A solution under the first values therefore extends to a numbered solution by filling the remaining slots from that solution. Conversely, reading each name’s first slot recovers such a solution.

The [validity argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Refutations/Renumbering.lean#L58-L69) needs coverage of shared names and a refutation. It does not need consistency. For a [valid dispute](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Refutations/Game.lean#L34-L43) at most one side has a solution. Otherwise the two assignments agree on the shared prefix, so they combine into a solution of the conjunction in contradiction to the refutation. Thus at most **one** extra side is permitted, even for a conflicting list. If both sides lack solutions under the first values, there is no difference.

## Reversing two entries changes the forced answer

Fix A = (p) and B = (¬p). Use the two clauses and their empty consequence as the three lines of the refutation. Both lists cover the sole shared name.

| List, in order | Named conclusion allows | Construction requires |
| --- | --- | --- |
| (p, 0), (p, 1) | A or B | A |
| (p, 1), (p, 0) | A or B | B |

The [main proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Interpolation.lean#L70-L80) instead uses a prefix given by a function on the first n indices. The check `main_iff` proves that the corresponding internal solution predicate is equivalent to [`SatisfiableAt`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Definitions.lean#L28-L35) in both directions, including when n is zero. No change to Theorem 1.1 is needed. For a named interface, requiring consistency or explicitly using first values removes the ambiguity.

## Reproduction and limits

Run the following from this directory, supplying a checkout containing the pinned source revision.

```sh
sh replay.sh /path/to/crypto-notes
```

The [extractor](extract.py) uses Git to read the original clause, [inference](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/ParityResolution.lean#L29-L37), [derivation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Derivation.lean#L10-L15), dispute, prefix and numbering definitions. [First.lean](First.lean) proves both rows of the table, the exact extra-answer criterion, the finite-prefix equivalence, exclusivity under validity, the three-line refutation, and the two orders of the example including validity. The [runner](replay.sh) compares [22 axiom reports](expected.log) with Lean 4.34.1 and Std. This checks the answer predicates and their relationship. The machine construction, its running time and the general validity transfer were inspected in the source. The example checks the required output for each order without executing a Turing machine.
