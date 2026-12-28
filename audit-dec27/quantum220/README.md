# Note 220 · Does deleting the empty subsystem change the separation?

**No.** In [Corollary 1.2][paper] the entropy vector has $2^n-1$ coordinates, one for each nonempty subset. [Lean][defs] takes the closure in a space with $2^n$ coordinates, including the empty subset. A projection can generally erase a strict inclusion, and projecting a closed set need not give a closed set. Here restoring the omitted coordinate to zero is a continuous inverse on both cones. The [formal strict inclusion][statements] therefore gives the separation in the paper’s coordinates.

## Which states are included?

[Theorem 1.1][paper] ranges over every mixed state of the 28 systems. In [the formal state][state], each system has its own natural dimension. The joint density matrix has a row and column for each assignment of basis indices to the systems. The [density predicate][mixed] requires a positive semidefinite complex matrix with trace one.

[The independent check](Coordinates.lean) proves `InequalityHolds` equivalent to the following explicit statement. For **every** assignment of positive local dimensions and **every** positive semidefinite complex matrix of trace one on that product basis, evaluate each marginal’s entropy and the original penalized expression with coefficient $10^5$. The result is nonnegative. Three details matter here.

* Zero in any dimension would make the joint basis empty and the trace zero. Dropping zero dimensions loses no state.
* The index tuple labels basis vectors. The matrix can have off-diagonal entries and need not factor over systems. There is no family-wise equality constraint on dimensions or states.
* The [penalty][penalty] runs over ordered distinct pairs within each separate family. The [earlier review][old] checks all 172 terms and the separating table. The coordinate proof here keeps those definitions unchanged.

The use of a product basis for a finite tensor product is the ordinary choice of orthonormal bases on the individual systems. The identification with abstract Hilbert spaces is a written interpretation. The Lean comparison begins with the matrix model.

## What happens to closure?

The new calculation of the [partial trace][mixed] sums the diagonal entries in the order induced by the retained and discarded indices. This is a reindexing of the full diagonal, so every marginal still has trace one. At the empty set the retained index is unique, so the marginal is the one-by-one identity. The [original base-two entropy][info] of this matrix is zero. These checks use no entropy inequality.

Let $P$ delete the empty coordinate and $R$ reinsert zero. Let $Q$ be the formal closure and $Q'$ the closure of the **projected state vectors**, taken independently in the smaller space. The proof establishes, for every $n$ and every real table $S$,

$$
S\in Q\quad\Longleftrightarrow\quad S(\varnothing)=0\ \text{ and }\ PS\in Q'.
$$

Forward, the zero coordinate condition passes to the closure, and $P$ is continuous. Backward, continuity of $R$ maps the smaller closure into the full one because it restores each projected state vector exactly. The closures range over all finite dimensions at once. No bound on the local dimensions of a sequence is needed.

There is a direct algebraic check on Theorem 1.1. Even on arbitrary tables, the only two occurrences of the empty entry in the [expression][basic] come from $I(a;b)-I(c;d)$. Each unconditioned mutual information contributes $-S(\varnothing)$ before the subtraction, so they cancel. All remaining terms condition on nonempty systems. This observation alone would not settle the cone question.

For the basic cone the same coordinate equivalence holds because its [definition][basic] includes $S(\varnothing)=0$. The independent witness in Theorem 1.1 thus survives the deletion, with the same violation for every penalty coefficient. The Lean result `strict_scope` proves equivalence of strict inclusions in the two representations for every $n\ge28$. The paper literally writes inequality of the two cones. For that last equivalence, `corollary_scope` takes the general subset inclusion as an explicit premise. This is exactly [the upstream inclusion][inclusion]. The actual upstream proof handles extra systems by [injective relabeling, restriction and extension of the witness][extra].

## Scope and replay

[assemble.sh](assemble.sh) extracts the selected CC0 definitions and statements from the pinned source, including the actual entropy, marginal, state, penalty and cones, then appends [Coordinates.lean](Coordinates.lean). [replay.sh](replay.sh) compiles this file with Lean 4.34.1, selected Mathlib imports and warnings as errors. It checks 16 axiom reports against [expected.log](expected.log). [verified.log](verified.log) is a second run.

With the [pinned Mathlib dependencies][manifest] built, run from this directory.

```sh
src=/absolute/path/to/crypto-notes
export LEAN_PATH="$(cd "$src/notes/000017-index-of-encryption-and-complexity-notes" && lake env printenv LEAN_PATH)"
sh replay.sh "$src"
```

These are specification equivalences and normalization checks. The replay does not rebuild the quantum entropy inequality, the separating witness or strong subadditivity.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/intro.tex#L26-L44
[state]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L14-L26
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L93-L99
[basic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L32-L50
[penalty]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L52-L91
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Statements.lean#L18-L32
[inclusion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Cones.lean#L43-L60
[extra]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Cones.lean#L13-L41
[mixed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Mixed.lean#L13-L27
[info]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Information.lean#L1-L20
[manifest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lake-manifest.json#L4-L13
[old]: ../../note-220/Entropy.md#what-the-formal-result-covers
