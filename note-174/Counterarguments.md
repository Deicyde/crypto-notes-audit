# Note 174 · How long does it take to write a short proof?

**A formula with 24 literal occurrences and a 15-line refutation can force every written refutation to be arbitrarily long.** The difference comes entirely from the lengths of the variable names. The authors explicitly account for those lengths in Lean. I found no contradiction of Theorem 11.7 or the separate main result about random formulas.

## What the paper commits to

[Section 11.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/lifting.tex#L107-L127) defines formula length as the number of literal occurrences. Theorem 11.7 promises a polynomial-time map, uses output length N to express both proof bounds, and requires N to be at least the input length. It does not explicitly say that a tape machine must run in a polynomial of the literal count for arbitrary unbounded variable names. The next paragraph does explicitly discuss automation in terms of the formula length and least refutation size. [The definition of a refutation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/prelim.tex#L11-L17) measures size in lines.

The surrounding mathematics uses an n-dimensional Boolean space. The proof takes n variables, pads the variable set and lists distinct clauses. This is compatible with indexing the occurring variables consecutively. The sentence about binary pointers and indices at line 127 concerns addresses **inside the constructed formula**. It makes no promise about external input names.

[The Lean statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Statements.lean#L115-L150) choose unary names, with no upper bound on their values. The reduction uses encoded input length for its time budget. The automation budget uses the sum of the encoded lengths of the input and proof. [The authors explain both choices and flag the converse as additional](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/README.md#L38-L53).

## An independent obstruction on the output tape

Take three variables with indices j, j+1 and j+2. Include each of the eight choices of signs as one three-literal clause. Every assignment falsifies a clause. A 15-line refutation starts with eight clauses, resolves the first variable in four pairs, the next in two pairs and the last in one pair.

Every written refutation of this formula must include the name j. Proofs may omit unnecessary axioms, use the same premise twice and introduce arbitrary derived lines justified by semantic implication. Nonetheless the [derivation rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Derivation.lean#L10-L15) forces the first line to have no premises. In [resolution over parities](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/ParityResolution.lean#L24-L37), that line must be an exact input clause. Every input clause contains j. Free renaming and axiom-by-index references are absent from this proof serialization.

Let B(L,k) be **any** running time bound depending only on the input's literal count L and its minimum proof line count k. Choose r at least the maximum of B(24,k) for 0 ≤ k ≤ 15. Set j = 2^r. In either the repository's unary or binary number format, the name j alone takes more than r bits. [The machine writes at most one bit per step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/TuringMachine.lean#L49-L73). It cannot write **any** valid refutation within the bound. The argument holds for every input string, even if finding a proof costs nothing.

[Lean checks the eight clauses and inference steps](ProofOutput174.lean#L215-L306) and [proves this impossibility for arbitrary machines and budgets](ProofOutput174.lean#L401-L419). It uses only an upper bound of 15 on the minimum. It never assumes 15 is optimal or that a proof must list all axioms.

This rules out replacing both encoded lengths by unencoded counts in the extra converse while retaining unrestricted names and the same output format. The published converse is about encoded lengths. The paper only makes the negative implication. A literal-count-only negative statement on raw tapes would already follow from the output obstruction, independently of P versus NP.

## What survives the test

* **The existential reduction.** The separate [map-size check](ProofSearch174.md) concerns the selected witness. Normalization preserves satisfiability, width and literal count, and keeps the normalized encoding polynomial in literal count. Reading arbitrary raw names still costs time in their encoded length. Dense input names or a bound on the original name lengths avoid this issue.
* **The downstream reduction.** [ProofSearch/Consequences.lean:28–58](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Consequences.lean#L28-L58) obtains the 3-CNF by a polynomial-time Cook–Levin map from strings and adds tautological padding. Its entire unary encoding is polynomial in the source input length. Direct composition is legitimate.
* **The negative automation theorem.** [Writing.lean:20–56](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Writing.lean#L20-L56) bounds the bits needed to convert a short ordinary resolution proof. That bound explicitly includes encoded formula data. [Consequences.lean:59–87](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Consequences.lean#L59-L87) uses it on the cheap branch and compares an output bit budget against a lower bound in lines on the expensive branch. Each comparison goes in the correct direction.
* **The converse.** [Converse.lean:90–130](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Converse.lean#L90-L130) searches by encoded proof length. A proof that names j already receives a correspondingly larger time budget.
* **Changing only the proof metric.** The [follow-up Lean proof](../note-174-automation/README.md#what-happens-if-only-the-proof-measure-changes) now verifies the compression argument for arbitrary coded variable types. With the full input length charged, counting proof lines gives the same automation property. The same follow-up isolates a separate cost of reading the input, even with a 21-bit proof.
* **Alternative proof formats.** A verifier could use an axiom index or a canonical naming table. Such a verifier would have a different output contract, and the lower bound here does not cover it. If the output must carry the original names, internal renumbering still leaves the cost of translating the proof back.

## Reproduction

[ProofOutput174.lean](ProofOutput174.lean) is standalone. [The generator](make_output_check.py) reads the shared CNF, derivation, parity-resolution, Turing machine and tree declarations from Git revision `a9d52cd52f439085d5bcb306a8c318cd258878e9`. The list, pair, Boolean and number encoders are specialized by hand from [Encoding.lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L95-L145). The generator checks those five source conventions. No upstream Mathlib build is needed.

```sh
python3 make_output_check.py /path/to/crypto-notes
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false ProofOutput174.lean
```

The first command is optional when using the generated file. The [saved output](ProofOutput174.log) lists only standard axioms. For the separate reduction-size check, use the replay instructions in [ProofSearch174.md](ProofSearch174.md).
