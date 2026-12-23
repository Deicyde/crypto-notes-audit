# Finding 34 · Does repeating clauses change the proof lower bound?

**No. Theorem 1.2 keeps its exponential lower bound, even if every variable gets a different name.** The [original example](../theorem-examples/README.md#note-173--repeating-a-clause-changes-size) changes the measured input size from 3 to 3,000 by repeating a clause. The new Lean checks show that any two accepted listings of the same source formula admit exactly the same refutation sizes at every fixed depth and fan-in. Here a refutation is a proof that no assignment makes the formula true.

This is an impact check for [finding 34](../FINDINGS.md), dated December 23, 2026. It adds no issue to the count.

## What changes and what survives

[Theorem 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/intro.tex#L25-L31) compares two proof systems. When bottom gates take at most *k* inputs, every refutation costs at least 2ⁿ symbols. With one extra input, some refutation costs only a polynomial in the formula size. The [formal proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Main.lean#L19-L54) uses a [renaming condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Formulas/ThreeCNF.lean#L44-L47) that preserves clause membership. It leaves the number of copies of each clause open.

| Change to the printed formula | Lean result |
|---|---|
| Repeat, remove duplicate copies or reorder clauses, keeping the same names | [The same proof lines work in both directions](Note173.lean). Each rule that reads a clause checks only that the clause occurs. |
| Also change the injective assignment of variable names | [Every attainable proof size is unchanged](Note173Names.lean#L123-L130). The proof renames each literal, preserves negation, and checks all six inference rules. This works for both depth measures. |
| Measure the short proof against the new input size | [The short proof still has a polynomial bound](Note173Names.lean#L131-L157) under the size conditions below. Every proof at the smaller fan-in still needs at least 2ⁿ symbols. |

A proof may mention variables outside the input. The translation maps those extra names to zero, which is allowed even when another variable already has that name. Translating in the opposite direction gives the reverse inclusion of attainable sizes. Neither translation needs to recover the original proof.

## Where the size assumptions enter

Let *F* and *G* be two listings of the same source formula. Use the same *d*, *k* and *n*. Write |*F*| for its number of literal occurrences. The [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Statements.lean#L26-L35) supplies upper and lower size bounds. For the transfer we only need

$$|F| \le n^{c(d+1)} = (n^{d+1})^c \le |G|^c.$$

A short proof of size at most $|F|^c$ therefore gives a proof of identical size at most $|G|^{c^2}$. The exponent can change. The lower bound $2^n$ is independent of the printed size and needs neither size assumption. The example with one clause only illustrates how the representation can change. It is satisfiable and plays no role in this proof.

The transfer assumes the proof bounds for *F*. It does not reprove the construction, guarantee that an arbitrary new listing can be printed efficiently, or compare the paper’s set-based calculus with the Lean list-based calculus.

## Reproduction

With Git and Elan available, pass a path to a local clone of [the upstream repository](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) containing commit `a9d52cd`. From the audit repository root run

```sh
sh finding-34/replay.sh /path/to/crypto-notes > /tmp/finding-34.log
diff -u finding-34/Lean.log /tmp/finding-34.log
```

[The script](replay.sh) reads the pinned Git objects without modifying the checkout. It uses Lean 4.34.1 and builds in a temporary directory. The original CNF and derivation modules are compiled directly. In the sequent calculus it replaces the Mathlib import with Std and spells ℕ as Nat. It extracts the original `clause` and `Renamed` definitions, dropping the unused finiteness fields of the source structure and unrelated declarations. This generalizes the source type. No rule or membership test changes.

[The recorded run](Lean.log) lists the axioms of the four checked results. Only `propext`, `Classical.choice` and `Quot.sound` occur. The checks do not rebuild the full upstream project.
