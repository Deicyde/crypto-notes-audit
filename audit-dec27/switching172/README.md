# Note 172 · What changes when one switch is added?

**For any seeded circuit W, adding one seed and one OR gate changes at most one entry in the set of truth tables it can produce.** The new set is exactly the old set together with the all-yes table. This remains true if W has unused gates, irrelevant seeds or no input bits. The [earlier review of finding 12](../../note-172/Note-172-review.md) checked a small circuit and described the general switch using named wires. [Toggle.lean](Toggle.lean) now constructs the entire replacement circuit, including its gate numbers, seed indices, output and acyclicity proof.

## What Lean checked

Each seed is a bit fixed across all input rows. A truth table is possible when one setting of the seeds makes the output match every row. The formal [seeded-circuit definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded/Circuits.lean#L40-L69) gives the output special treatment. Its value comes directly from the requested table. Moving it away from the last position turns it into an ordinary gate. Failing to handle that change would leave a hole in the argument.

| Check | What it establishes |
|---|---|
| `size`, `at_old`, `at_node`, `at_control` | The extension adds exactly two nodes. A projection restores the former output to its prescribed value, preserves all earlier arguments and fixes the new seed. |
| `reduce`, `off`, `on` | With the seed off, each new constraint follows from at most one old constraint for the same table. With it on, the all-yes target reduces to the old constraints for any table. |
| `evaluated`, `realizes` | Every original circuit has at least one possible table. Evaluate in gate order with all seeds false. This supplies a concrete input to the preceding argument. |
| `restore_value`, `recover`, `behavior`, `range_iff` | Every solution of the extension yields a valid old computation. A single bit shared across rows either passes its answers through or replaces every answer by yes. No other table is added. |

## Why even the random projection condition permits this

[Paper Lemma 10.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/lifting.tex#L25-L33) asks for equal satisfiability and also requires a random substitution to simplify formulas. The [formal switching property](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Basics/Switches.lean#L7-L15) keeps the simplification test and a one-way reduction. Could the simplification test itself force the missing direction?

Suppose W passes that test for an original circuit U. Given a formula on the extended circuit, first use the fixed off projection. Each literal becomes one literal or a constant, so term width cannot increase. Apply W’s existing test to these projected terms. Assign each original term the group of its image. Two terms that collapse to the same image now go to the same group.

For each draw of the original random projection, composing the two substitutions gives the same set of projected terms in each group. Thus the very same decision trees work, and every failure probability is unchanged. The projection still reduces the constraints by [transitivity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Basics/Projections.lean#L143-L155). For the size bound, increasing the existential constant C to C + 2 pays for both extra nodes whenever h, k and the original size are positive. Taking h = k = n and an original one-gate circuit that always says no, the polynomial budget fits below the paper’s ceiling $2^n$ for all sufficiently large n. The extended circuit can always say yes. This tests which witnesses the statement permits. The [paper’s particular wiring](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/compiler.tex#L42-L52) gives a separate argument for equal satisfiability.

[Inheritance.lean](Inheritance.lean) checks this probability argument on the original definitions. The theorem `precompose` works for **any** fixed reduction before a switching law. The identity in `grouped` holds separately for every draw and group, even when terms merge. No independence assumption enters.

A second check asks how much the existence of a switching law alone can tell us. Given constraints P and Q with Q satisfiable, `switches_iff` says that a law from P to Q exists exactly when P is satisfiable. In one direction take any projection in the support and pull back a solution of Q. In the other direction fix a solution of P and substitute its constants. Every group then has a depth-zero decision tree. Indeed `separation` shows that when P has a solution and Q has none, the full switching test can hold for every width and depth parameter even though a reverse reduction is impossible. This isolates the missing implication at the level of constraints. It makes no claim that the published construction picks such a witness.

## Effect on the main theorems

The [formal lifting theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Lifting.lean#L83-L99) uses one-way reduction. The switch preserves that property, and any formula reducing to the extended circuit also reduces to W. The [use in the Frege proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Lifting.lean#L129-L136) takes the size and proof bound. Theorem 1.2 uses a [separate algebraic argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Algebraic.lean#L126-L134).

There is a further check on Theorem 1.1. If the final circuit-size formula for a target is unsatisfiable, then **every** seeded circuit within that size budget must miss the target. Otherwise the [encoding projection](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded.lean#L94-L103) would give a satisfying assignment to the final formula. The all-yes table already has a one-gate ordinary circuit. Adding it cannot turn a genuine impossible case of the main theorem into a solvable one. See the [separate review of this implication](../../v1-audit/172/README.md).

## What the combined check adds to finding 12

[Fixed.lean](Fixed.lean) joins the circuit construction to the full random switching test on the upstream definitions. In `augmented_iff`, the [formal statement of Lemma 10.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Masking.lean#L54-L58) is equivalent to requiring in addition that the chosen replacement can produce the all-yes table. One replacement serves every target. The random projection may depend on the target. The forward proof increases the existential constant from $C$ to $C+2$, so the size premise also becomes stricter.

Taking that formal statement as a hypothesis, `under_paper_cap` gives a separation for every sufficiently large $n$ with $h=k=n$. A one-gate circuit that always says no misses the all-yes table. Its replacement passes the switching test and can say yes everywhere, within the [paper’s $2^n$ ceiling](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/lifting.tex#L25-L33). This example isolates Lemma 10.2. Its impossible output equation already violates [local consistency](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Basics/Strategies.lean#L20-L29) with no answers remembered. The [earlier slot construction](../../note-172/Note-172-review.md) addresses that separate premise of Theorem 10.3(b).

[Fresh.lean](Fresh.lean) proves the safeguard for the main theorems directly. If either the ordinary formula or the split 4-CNF is unsatisfiable, every seeded circuit within its size budget misses that target. This follows from the [two encoding lemmas](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded.lean#L93-L103) alone.

The file also extends the [upstream result on extra variable names](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Checks/Encodings.lean#L16-L23) to any injective renaming. Given the [Frege](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Main.lean#L44-L48) and [algebraic](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Algebraic.lean#L125-L128) lower bounds as hypotheses, the same constants work for the ordinary formula when proofs may use additional names. The input clauses stay unchanged apart from renaming. Adding [axioms that define new variables](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/limits.tex#L9) remains outside this check.

## Reproduction and limits

Run the following in this directory with Lean 4.34.1 and Python 3.11 or later.

```sh
sh replay.sh /absolute/path/to/crypto-notes
```

The script regenerates the [existing extraction](../../note-172/extract.py) from the pinned checkout, checks it byte for byte, and uses only its definition section before appending the new proof body. It represents sets by predicates and expands set-builder notation. The [13 axiom reports](expected.log) cover the circuit construction, projections, evaluation and exact range. This first replay uses the standard library.

The [native check](native.sh) of the switching law uses the upstream Mathlib project. From the pinned upstream checkout, with AUDIT set to this audit checkout’s absolute path, run

```sh
SOURCE="$PWD"
cd notes/000017-index-of-encryption-and-complexity-notes
lake exe cache get
lake build CircuitBounds.Basics.Switches Shared.Probability.Events
lake env sh "$AUDIT/audit-dec27/switching172/native.sh" "$SOURCE"
```

The [eight additional reports](native.log) cover precomposition and the general separation. To check the entire implication and the encoding safeguard together, continue in the same directory.

```sh
lake build CircuitBounds.Seeded CircuitBounds.Seeded.Circuits Shared.LinearAlgebra.GrowthTactic
lake env sh "$AUDIT/audit-dec27/switching172/combined.sh" "$SOURCE"
```

The combined run repeats the eight reports and adds [28 more](combined.log). The 18 in `Fixed` include a native version of the 13 circuit checks. The ten in `Fresh` cover renaming, the two conditional applications and the encoding safeguard. The equivalence and size comparison take the statement of the switching lemma as an input where indicated. The correspondence to that statement, the local consistency observation and the application to the paper are checked by reading the sources. These replays do not rebuild the full lifting proof.
