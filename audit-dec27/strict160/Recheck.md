# Note 160 · Which lower bound does the sparse repair give?

[Finding 92](../../note-160-strict/README.md) concerns the gap between the original table construction and the paper’s restricted-input remark. The [paper’s Theorem 1.3(b)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/intro.tex#L34-L43) concerns QBF as a whole. The [remark after Lemma 9.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/qbf.tex#L31-L36) gives the additional restrictions. The authors [identify this omission](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/README.md#L47-L54). Their paper already has a separate circuit argument. The original Lean construction needs an extra step to justify that remark.

## Which way does the implication go?

Take a machine required to answer every closed formula with at most three literals per clause and strict alternation. Allow either first quantifier. Give the machine arbitrary behavior outside this set and at finitely many initial lengths.

Every formula in the [sparse promise](../../note-160-strict/Sparse.lean#L15-L20) still belongs to that set. The [underlying restriction](../../note-160-strict/StrictBound.lean#L16-L27) requires an existential first quantifier, and the sparse promise imposes further conditions including bit length 2ʲ + 11. An algorithm that works throughout the larger set works on this subset too. The sparse result supplies a failing input above any proposed cutoff. This rules out a solver on either of the two individual restrictions as well.

The quantifiers matter. Each machine, time constant and minimum length can give a different witness. The result allows many easy lengths, including some of the displayed sparse lengths, and the restricted witnesses start with ∃. The [separate universal-first argument](../universal160/README.md) transfers these bounds by changing exactly six bits of the prefix. The [flipped rule](../../note-160-strict/Scope.lean#L16-L55) agrees with QBF on both orientations and disagrees on the original raw prefix, but has no promised fast implementation.

## Time and encoding

* [The multitape check](../../note-160-strict/Sparse.lean#L143-L162) rules out even one correct first output bit by the deadline. The [original class](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Classes.lean#L29-L33) requires a halted singleton output. Such an output would have the correct first bit at the deadline.
* [The uniform RAM check](../../note-160-strict/Sparse.lean#L97-L110) gives an incorrect state bit at some step at or after the deadline. This negates the [paper’s stability requirement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L22-L29) and [the formal one](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L153-L158). The erroneous step need not equal the deadline.
* [The input definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L86-L106) permits unused, distinct binary variable names. The [printer and length calculation](../../note-160-strict/Sparse.lean#L17-L95) use that freedom. The specific sparse lengths and common prefixes depend on this encoding. We make no claim that they survive a bound on variable names or a canonical renumbering.

## What the new Lean check recovers

[PromiseUse.lean](PromiseUse.lean) imports the earlier sparse proof and the original statement types. Its `PaperInputs` predicate puts no condition on the first quantifier. For every fixed ε strictly between 0 and 1/3, it checks the following consequences of the repair.

* `no_first_bit` allows a different observation time on every input. Even with that freedom, some arbitrarily long promised inputs never display the right first bit by the proposed deadline.
* `any_completion` applies to every total language agreeing with QBF on all sufficiently long promised inputs, irrespective of the other answers. Taking QBF itself gives `numbered`, with the original type [QBFLowerBound][numbered].
* `no_stable_ram` only uses uniform instruction generation, input fit and the word width bound. It does not require the width and packing schedules to be constructible. Specializing to the original hypotheses gives `numbered_ram`, of type [RAMLowerBound][numbered].

This checks the logical connection to both numbered propositions. It reuses the audit reduction and upstream lemmas. The two numbered conclusions are outputs of this check.

## Reproduction

Use the [pinned source][numbered] and Lean 4.34.1. From that checkout with AUDIT set to the absolute path of this audit repo, run

```sh
SOURCE="$PWD"
cd notes/000017-index-of-encryption-and-complexity-notes
lake exe cache get
lake build SizeDepth.LowerBound SizeDepth.RAM.Textbook SizeDepth.Statements
lake env sh "$AUDIT/audit-dec27/strict160/replay.sh" "$SOURCE"
```

The [runner](replay.sh) checks the [original 130 reports](../../note-160-strict/expected.log) before comparing the [six new reports](expected.log). In this audit the original 21-module replay matched exactly. We retained the checked dependencies, compared their inputs with the committed files, rebuilt `Sparse` and compiled the extension against it. The combined runner reproduces both stages in a single temporary directory.

[numbered]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Statements.lean#L39-L54
