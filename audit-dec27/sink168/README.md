# Note 168 · What if only the selected cubes have a query limit?

[Finding 79](../../note-168/README.md) survives this check. Even an algorithm designed for the selected instances, with no cost limit on discarded instances, faces the same asymptotic lower bounds. This matters because the published [randomized budgets](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Definitions.lean#L96-L128) apply on **every** input. Applying the final theorem directly to a promise about just some inputs would leave a gap.

The distinction matters for [Theorems 1.1–1.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/intro.tex#L15-L43). The paper asks for a distribution on abstract cubes on which success above 1/n is expensive. The [Lean statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Statements.lean#L15-L47) have that same threshold. Neither requires a geometric realization. We tested the separate audit claim about retaining hardness after selecting cubes with a three-dimensional obstruction.

## Condition before constructing the input

Write I for the sampled instance, E for the selection event with probability p > 0, and f(I) for what the algorithm is asked to solve. Use the law of f(I) after conditioning I on E. No independence is needed. E can depend on data that f discards.

Fix any one deterministic tree in the randomized algorithm. [Proposition 6.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds/Simulation.lean#L80-L91) bounds the probability of the **joint event** that the tree succeeds and stays within its budget. In the rounds model this includes both at most Q total queries and fewer than T rounds. In the sequential model take Q < T. The bound is (Q + 1)ε. The [construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds.lean#L36-L67) supplies it for both the orientation and the objective with its outmap.

On E, suppose every successful run of the tree stays within budget. Then

> Pr(E and success) ≤ Pr(success and within budget) ≤ (Q + 1)ε.

Divide by p and average over the trees. Neither failures on E nor any run off E need a cost bound. The algorithm may know the conditioned law. It chooses its random tree independently of the particular sampled instance. For a fixed [quantum schedule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Definitions.lean#L130-L157), dropping the nonnegative contributions off E gives the same argument with (2Q + 1)²ε. These are precisely the four cases in [Resists](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds/Hardness.lean#L17-L27).

The joint bound itself transfers too. Take “success and within budget” as the event to bound, making the cost premise automatic. Thus the [expected-cost argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds/Hardness.lean#L59-L72) for an always-correct randomized algorithm on the selected law still works. If the transferred bound at Q is at most 1/2, expected cost is at least (Q + 1)/2.

## How much probability can the selection cost?

Keep the two choices of parameters separate.

* **Paper.** The [displayed choices](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L50-L60) give (2Q + 1)²ε ≤ (L + 1)/n². It suffices that p ≥ (L + 1)/n. The [original root event](../../note-168/README.md#probability-for-one-trial) has p tending to one and L grows at most logarithmically. This proves the claim for those schedules, including the [value problem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L62-L72).
* **Lean construction.** Suppose n and Q are at most 2^g and h ≥ 36g. With the original [Parameters.error](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds/Parameters.lean#L15-L43), (2Q + 1)²ε ≤ exp(−2g)/n. The source proof uses only 7g of the available 9g in the exponent. Keeping the other 2g shows that even p ≥ 1/n² suffices, since exp(−2g) ≤ 1/n². The [actual witnesses](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds/Parameters.lean#L65-L108) take g = n^γ, with a small fixed positive γ chosen for each requested sequential exponent loss. Use those witnesses inside the existence proof. Its exported inequality alone has already discarded the extra factor.

Both give success at most 1/n below the stated cost threshold, exactly what the strict success test needs. The second calculation does **not** apply to the [finite paper example](../../note-168/FullInstance.md). There Q = 2^484 requires g ≥ 484, whereas h = 2,873 is below 36 × 484. No claim is made that conditioning preserves the same finite constant in [Theorem 6.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Statements.lean#L37-L44).

As a further check on the quantifiers, suppose a label determined by I selects one of M algorithms, each meeting the same budget on its own selected inputs. Apply the joint bound on each part of E and sum before dividing by p. This costs at most M times the displayed bound, including when the choice discloses some hidden information. Under the second schedule M ≤ p exp(2g) suffices. This counting argument does not give away the full location of an arbitrary face for free.

## Reproduction

[Transfer.lean](Transfer.lean) imports the original probability library and parameter definitions. Its first two proofs check the conditioning step for given joint or nonnegative expectation bounds. Its last two check the stronger reserve and the 1/n² threshold. The application to the four clauses, the paper schedule, the label argument and the connection to the earlier geometric construction are written arguments. This file neither rebuilds the geometric construction nor identifies the two [different value encodings](../../v1-audit/168/README.md).

Use absolute paths to the audit and the [pinned source](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9).

```sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build UniqueSink.LowerBounds.Parameters Shared.Probability.Conditioning
lake env sh "$AUDIT/audit-dec27/sink168/replay.sh" "$SOURCE"
```

The [runner](replay.sh) checks the pin and compares the four [recorded axiom reports](expected.log) from Lean 4.34.1. Only propositional extensionality, classical choice and quotient soundness occur.
