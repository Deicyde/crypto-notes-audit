# Note 173 · Can we remove every chain for an unused address?

**Yes. Both separation theorems still hold.** This check constructs a second pair of formulas in the same language and runs the proofs again. It also gives a counterexample to reading the [intermediate specification][interface] as a complete description of which answers are accepted. The counterexample concerns the specification of the witness. It leaves the two main conclusions intact.

At depth one, input one and the assignment that sets every bit to true, the original arithmetic problem accepts more than $2^{6000}$ different **answer numbers**. The second problem accepts at most 56,760 under *any* assignment. Yet at every depth and every input, a reduction from one problem exists at cost $k$ exactly when one from the other does, even if we prescribe the target input in advance. The [previous comparison](../arith173/README.md) counted clauses. This time the gap is between valid answers to the same instance.

## Where a problem could enter the main proof

[The paper][layout] creates one chain per old variable and one per literal position. [The source arithmetic predicate][lift] creates the first kind of chain for every number up to a bound. The source [explains this choice][reason]. There are two different proof obligations.

* The lower bound [interprets arithmetic solutions][lower] as false clauses of a finite formula. Removing solutions only helps that direction.
* [Lemma 17.2][lemma] needs to **prove a solution exists** at the next induction level. Removing clauses could make this false. In particular, [the formal argument][all] uses a unique uncolored row at *every* bounded address, including the ones we propose to discard. A relabeling of finite query trees does not establish this part in arbitrary arithmetic models.

## Which clauses remain?

[Guard.lean](Guard.lean) defines an address to be used if it occurs in at least one literal of an accepted clause at the previous stage. [Family.lean](Family.lean) adds this condition to the variable-chain case at every lift. It leaves the numerical bound and all other constructors in place, with recursive calls now referring to the smaller family. A clause in the new family belongs to the original one in every source [`Numbers` interpretation][models].

Over the ordinary naturals [Occurs.lean](Occurs.lean) checks that all variables of the ordering principle occur, and that each [trimmed lift](../trim173/Trim.lean) preserves this property. This includes auxiliary variables at both ends of each split. [Encode.lean](Encode.lean) checks the six constructors in both directions. A witness to occurrence recovers a preimage for the corresponding address, so the converse no longer requires a variable for every spare number.

[Identical.lean](Identical.lean) proves two bijections for every positive input and every depth. One pairs the variables of the trimmed formula with the occurring addresses. The other pairs its clause identifiers with the accepted triples. They preserve the variable and sign of **each of the three literal positions**. This rules out accidental duplication, omitted clauses and a match based on cardinalities alone.

## Why the arithmetic proof survives

For every variable that occurs, [the original chain argument][all] still gives exactly one uncolored row. For every other address there might be none or many. In either case, define the hidden assignment there to be false.

[Hidden.lean](Hidden.lean) checks the two definitions of this assignment. On an occurring address, “some uncolored row holds one” and “every uncolored row holds one” agree. On an unused address, both definitions explicitly require occurrence and are false. The occurrence test has a bounded existential definition at level one. Both definitions therefore still fit at level two. The [substitution step][substitute] costs just one level of induction as before.

[Upper.lean](Upper.lean) now proves the guarded version of Lemma 17.2. Each of the three addresses needed when inspecting an old clause occurs in that very clause. This supplies every use of uniqueness and existence that remains in the proof. Iteration from the ordering principle gives [Proposition 17.3][provable] for the guarded coding in all the models quantified over by the source.

[Strict.lean](Strict.lean) constructs the new formulas for finding a false clause and asserting one exists. It proves the exact meaning of both formulas in the source semantics and reuses the original decoder for the lower bound. [Budgets.lean](Budgets.lean) goes the other way by encoding solutions of the trimmed formula. It checks both unrestricted input trees and each fixed target input. At input zero both arithmetic problems accept exactly the special answer zero. A fixed target input is then possible precisely when its binary length fits the budget.

## What the interface leaves open

[Pair.lean](Pair.lean) proves `Active173.two`. For each depth it gives two pairs of witnesses satisfying the original `FalseClauseProblem` specification. Each pair has the strict sentence and totality separation at levels $d+2$ and $d+1$, and the power lower bound for reductions to every eligible target. These are the claims behind [Theorem 7.1][theory] and [Theorem 17.5][search]. The choice of witnesses precedes the input, assignment, target and budget.

For every model, assignment and input, each accepted answer to the guarded problem is also accepted by the original one. The reverse implication fails at **every positive input after at least one lift**, already on the all-true assignment. [Answers.lean](Answers.lean) uses the first split clause of a link for every old address. Each is a repeated negative literal and therefore false under this one assignment. Encoding these triples gives distinct natural numbers. [Different.lean](Different.lean) bounds the number of answers to the guarded problem by the number of its clauses.

In detail, for depth $t\ge1$ and $a\ge1$, let $G(\alpha)$ and $R(\alpha)$ be the respective counts of guarded and original solutions. Then for every assignment $\alpha$

$$
G(\alpha)\,(16a^2)^{1024^t-6(t+1)} < R(\text{all true}).
$$

Thus `interface_does_not_specify_graph` rules out deriving the exact original answer predicate from the interface alone. The [actual upstream construction][witnesses] already proves that equivalence locally. The main statements are existential. Neither requires all possible witnesses to have identical sets of solutions.

**Scope.** The guarded family, its upper proof and the second witness are audit constructions. We made no change to upstream Lean. The correspondence with the trimmed finite formulas uses standard naturals. The arguments in arbitrary models use the new tuple predicate in [Buss's language][formal]. They do not implement a change to consecutive polynomial-time indices in every nonstandard model, nor establish a uniform time bound for producing the reductions.

## Replay

Use the full audit checkout, Lean 4.34.1 and [the pinned source][pin]. Set the two paths to absolute paths.

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
CHECK="$AUDIT/audit-dec27/active173"
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build $(python3 -I -B "$CHECK/../arith173/bundle.py" "$SOURCE" --imports)
lake env sh "$CHECK/replay.sh" "$SOURCE"
~~~

[The runner](replay.sh) rebuilds the [42 pinned upstream modules](../arith173/bundle.py), then the prior [101](../trim173/expected.log) and [114](../arith173/expected.log) reports, then [the 12 files here](assemble.py). Only the upstream unit disables linting. The runner rejects warnings and proof placeholders and compares the fresh axiom reports with the earlier runs. The [separate outputs](expected.log) and [combined replay](verified.log) matched on all 51 new reports.

[interface]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable.lean#L68-L77
[layout]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/arithmetic.tex#L28-L57
[lift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/Clauses.lean#L84-L108
[reason]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/Clauses.lean#L3-L10
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic.lean#L17-L37
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/arithmetic.tex#L63-L82
[all]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/Lift.lean#L115-L168
[models]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Numbers.lean#L5-L28
[substitute]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/Induction.lean#L104-L109
[provable]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/arithmetic.tex#L84-L90
[theory]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/reach.tex#L7-L10
[search]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/arithmetic.tex#L94-L102
[witnesses]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable.lean#L79-L107
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/formal.tex#L3-L5
[pin]: https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9
