# Note 160 · The three-literal restriction needs its own proof

**A solver can be correct on every input described in the paper’s restricted QBF remark and wrong on every output of the original Lean construction.** The new [scope check](Scope.lean#L15-L46) proves this for a single answer rule. It also proves that rule cannot run in the proposed fast time. This is a gap in what the original formal proof covers. We supplied a [separate Lean proof of the restricted lower bound](StrictBound.lean#L90-L151).

The distinction concerns which inputs must get a correct answer. Quantified Boolean formulas (QBF) ask whether a statement is true after variables are chosen by existential and universal quantifiers. A clause is an OR of literals, and the matrix requires all its clauses to hold.

## What the two arguments establish

The [remark following Lemma 9.2][remark] says the paper’s construction has “clauses of at most three literals” and that dummy variables can make the quantifiers “alternate strictly”. The paper uses a [circuit with one variable per gate][circuit]. Its claim about the lower bound applies even if the solver only has to give correct answers on these restricted inputs.

The [Lean statement of Theorem 1.3(b)][spec] is about QBF in general. The [more flexible theorem][multitape] still requires correct answers on **all closed formulas**. A lower bound for handling every closed formula need not hold for handling just a subset. The [library’s version of Lemma 9.2][reduction] only requires its images to be closed, to give the right answers, and to be printable within the stated time. Neither width nor strict alternation appears there.

The original Lean proof uses a [table game][instance]. Its last column is a whole block of existential choices. Even one row of that column gives consecutive existential choices for the concrete alphabet. This excludes **every** output with that prefix from the strict promise, independently of the matrix.

Take the answer rule that returns the truth of QBF on the restricted inputs and the opposite everywhere else. [`opposite` and `reverses`](Scope.lean#L20-L44) show that using the old prefix as a direct reduction to this rule reverses the answer on every input. The example distinguishes the correctness guarantees. It supplies no fast algorithm, and the restricted lower bound is true.

## How wide is the original construction?

The raw clause sizes are much larger than three. We checked two different questions.

| Question | Lean result |
|---|---|
| What does the indicated printing recipe write? | Every raw forbidden-pattern clause for a translated alternating machine contains at least **746,496 literal occurrences** on at least **248,832 distinct variable names**. |
| Could another collection of clauses express exactly the same condition on those bits? | If there is an accepting path within the specified step count and the step count covers the input length, **some clause must mention at least 15,552 distinct variables**. This second bound holds for every CNF agreeing on every assignment under that decoder. |

**Where the first number comes from.** For q states and t tapes, [the table alphabet](OriginalShape.lean#L147-L174) has size A = $8q \cdot 3^t \cdot 36^{t+1}$. The [translation of an alternating machine][plain] includes a direction bit in the state and an input tape, so q ≥ 2 and t ≥ 1. Thus A ≥ 62,208. The proof takes one coordinate for every alphabet symbol. It uses four columns per row and [concatenates three row patterns][forbid] per clause. This gives 12A literal occurrences and at least 4A distinct names, even if rows repeat.

For just the [name check at index zero][name], the concrete recipe emits at least $2^{248832}$ clauses. At least $2^{124416}$ **distinct non-tautological Boolean functions** occur as individual clauses. [The count](Scope.lean#L47-L95) is proved symbolically. It does not require generating these lists. The constants depend on the construction and are compatible with its asymptotic running-time claim.

**Where the second number comes from.** The [sensitivity argument](OriginalShape.lean#L409-L432) starts from an assignment that fails the condition. If changing any one of K different bits separately can make it pass, a clause false at that assignment must mention every one of those bits. Otherwise at least one change would leave it false.

For the table’s name column, the all-zero word is decoded to some bit. Require the opposite bit and hold the other data fixed. Turning on any one of at least 15,552 individual positions produces a one-hot word with the required bit. [The name condition alone](OriginalShape.lean#L526-L549) gives this bound without an acceptance hypothesis. For [the whole referee](OriginalShape.lean#L550-L604), an accepting path supplies a compatible history and defence.

This is a statement about the **same truth value on each assignment** with the given decoder. It does not exclude changing the representation, adding variables whose values can be chosen, or preserving only the truth of the quantified formula. The lower bounds on the raw list and the lower bound on all pointwise rewrites have different scopes.

The raw counts specialize the particular constructors used inside the existential proofs. [OriginalShape.lean](OriginalShape.lean#L190-L215) spells out the name-rule component from the upstream row indices and filter. The source comparison identifies that component. The theorems do not extract a unique printer from an existential proposition or constrain other witnesses to Lemma 9.2.

## How the new reduction gets down to three

1. For a clause with literals ℓ₀ through ℓₘ₋₁, introduce m+1 fresh bits y₀ through yₘ. Require y₀ and ¬yₘ. For each i below m, add the clause ¬yᵢ ∨ ℓᵢ ∨ yᵢ₊₁. The chain has to change from true to false somewhere. It can do so at any true literal. An empty clause gives two contradictory requirements. [Piece.lean](Piece.lean#L18-L39) proves both directions and the width bound.
2. Give different pieces disjoint names and put their new existential choices after the old choices. [Combine.lean](Combine.lean) proves that the original quantified game is preserved and all variables are bound.
3. Replace each quantifier by a universal-existential pair. One variable plays the original role, and the other is unused. [Alternation.lean](Alternation.lean#L47-L73) proves exact doubling at this step. One additional unused existential variable at the start supplies the length padding. The final quantifiers alternate strictly, starting existentially.
4. Keep the time bound. A polynomial-time rewrite of the entire formula could lose the exponent. [PrintStrict.lean](PrintStrict.lean#L33-L87) processes each small piece separately, printing the auxiliary names and the clauses in separate passes. [StrictReduction.lean](StrictReduction.lean) carries the original T times a power of log T bound through the game simulation.
5. Use the [fixed-length reductions](StrictBound.lean#L43-L88) to retain the [earlier layout and padding result](../note-160-layout/QBF.md). At each permitted length n, all the inputs share a prefix leaving only O(n/log n) bits that can vary. The final promise imposes the clause and quantifier restrictions at the same time.

## What the final statements require

For each fixed 0 < ε < 1/3 the exponent is 4/3 − ε. The [promise](StrictBound.lean#L14-L28) consists entirely of closed formulas with at most three literals per clause, strictly alternating quantifiers beginning with ∃, and the stated padding.

* [Multitape machines](StrictBound.lean#L127-L144) cannot decide any total language agreeing with QBF on this promise in that time. The time bound applies to all inputs. Answers outside the promise can be arbitrary.
* [Uniform RAM processors](StrictBound.lean#L90-L103) can use arbitrary, even uncomputable, width and packing rules obeying the original input-fit and subpolynomial width conditions. For every proposed time constant there are arbitrarily long promised inputs with a wrong low bit at some time **at or after** the deadline.
* [Textbook word RAMs](StrictBound.lean#L105-L125) have one input bit per cell and no random words. With any subpolynomial width schedule there are arbitrarily long promised inputs on which the program fails to halt with the correct single output by the deadline.

No main theorem is contradicted. The new proof establishes the restricted case directly and strengthens it in the stated directions.

## Reproduction

Start at the root of a clean upstream checkout at [a9d52cd52f439085d5bcb306a8c318cd258878e9][pin]. Use Lean 4.34.1 and set AUDIT to the absolute path of this audit repository.

```sh
SOURCE="$PWD"
cd notes/000017-index-of-encryption-and-complexity-notes
lake exe cache get
lake build SizeDepth.LowerBound SizeDepth.RAM.Textbook
lake env sh "$AUDIT/note-160-strict/replay.sh" "$SOURCE"
```

The [runner](replay.sh) builds nine prerequisite modules from [note-160-layout](../note-160-layout/) and eight new ones here. It checks [119 axiom reports](expected.log), including 76 from these eight modules. With the pinned dependencies compiled, LEAN_PATH can also be set directly. The printer and time estimates adapt the upstream proof of Lemma 9.2.

[pin]: https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9
[remark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/qbf.tex#L35-L37
[circuit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/qbf.tex#L20-L33
[spec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Statements.lean#L39-L42
[multitape]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound.lean#L38-L52
[reduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Reduction.lean#L30-L52
[instance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Instance.lean#L132-L161
[plain]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/PlainMachine.lean#L149-L158
[forbid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/LocalRules.lean#L78-L83
[name]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Referee.lean#L28-L33
