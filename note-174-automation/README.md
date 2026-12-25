# Note 174 · Which length matters when searching for a proof?

**Four one-literal clauses can force a proof writer to read to within three bits of the end of an arbitrarily long input, even when a 21-bit proof exists.** The long variable need never appear in the proof. This separates the cost of *reading* a formula from the [earlier cost of writing long names](../note-174/Counterarguments.md).

The [paper’s proof-search section][paper] counts literal occurrences for formula length and [lines for proof size][lines]. Its automation claim concerns an algorithm given an unsatisfiable formula and asked to write a proof of that fact. The [Lean definition][spec] charges for all encoded bits in both quantities. We changed one measure at a time, keeping the upstream tape machine and proof format fixed.

## How far the machine must read

Write $x_j$ for the variable numbered j. Pick any natural number k. Consider these two formulas, in the order shown.

| Input | Formula | Encoded input bits | Shortest proof, three lines | Step lower bound if correct on both |
|---|---|---:|---:|---:|
| A | $x_k \land x_0 \land x_1 \land \lnot x_0$ | $2k+33$ | 21 bits | $2k+30$ |
| B | $x_k \land x_0 \land x_1 \land \lnot x_1$ | $2k+35$ | 25 bits | $2k+30$ |

The three proof lines use a variable, its negation and the contradiction they imply. In A use variable 0, in B use variable 1. [Lean proves these are the exact minima](Minimum.lean). To see why the positive unit is indispensable, set just that variable to false. Every other kind of input clause is true, so a proof omitting that unit could never reach a contradiction. Setting every variable to true gives the same argument for the negative unit. Together with the required empty clause these force three distinct lines. The proof tape charges for each of them, in any order.

For example, when k = 500,000, A is 1,000,033 bits long. Every deterministic machine that eventually writes a valid proof on both inputs must take at least 1,000,030 steps on A **and** on B. It must actually visit bit 1,000,030 on each tape. Merely waiting that many steps would not suffice.

Why can’t one proof work for both?

1. The [proof system][rules] stores a list of lines. A line can come from an input clause or follow from earlier lines. If the same list works on both formulas, it also works using only their common clauses. At any line that uses an input clause available on only one side, take the justification from the other derivation. [Lean checks the argument](InputCost.lean#L59-L94) even when the two derivations justify identical lines in different ways.
2. The common clauses can all be true at once. Assign true to every variable. Soundness therefore rules out a shared proof.
3. With [the original unary coding][encoding], the first $2k+29$ bits agree. A machine starting at cell one and moving at most one cell per step must reach the next cell before it can give different results. The [head-position proof](InputCost.lean#L267-L320) allows the machines on the two inputs to finish at different times. [`final_name`](InputCost.lean#L381-L411) combines this with the exact tape lengths.

Even a deadline that depends on **all three counts at once** fails. Give the deadline rule the literal count, minimum proof line count and minimum proof bit length. It can only choose between two fixed times on this pair. [`joint_obstruction`](Matched.lean) chooses k large enough that the differing bit lies beyond both deadlines. At least one run must fail. The deadline rule need not be computable. These numbers determine the deadline only. They are not extra input to the machine.

## No time allowance based only on literals and proof bits suffices

The [three-clause test](InputCost.lean#L98-L246) removes the dependence on unary coding. Take any infinite set of names with an injective tree code in the upstream tape format. Choose two different fixed names v and w. On the two inputs below the first name k is long, and each proof can ignore k.

* $x_k \land x_v \land \lnot x_v$
* $x_k \land x_w \land \lnot x_w$

For **any** proposed time allowance depending only on the literal count and the *true minimum* proof bit length, some such input misses its deadline. The bound can be nonmonotone and need not be computable. The two shortest proofs may have different lengths. Both lengths are bounded by one constant determined by v and w, so there are only finitely many deadlines to consider. Choose k long enough that its first clause hides the rest of the input through all of them. The same argument works for every fixed literal count of at least three by repeating the positive clause on k at the end.

This failure would persist even if P = NP. It concerns a sequential machine given unrestricted names on its input tape. It does not apply to a normalized representation with polynomially bounded names or to a different access model.

## What if the machine knows all the lengths for free?

The first pair of four-clause inputs has different tape lengths. Giving the machine their lengths would distinguish them. A [second pair](Matched.lean) removes that shortcut. The table lists the clauses in tape order, with one row per formula.

| Input | First | Second | Third | Fourth |
|---|---|---|---|---|
| A′ | $x_{k+9}$ | $x_8$ | $x_0$ | $\lnot x_0 \lor \lnot x_0 \lor \lnot x_0$ |
| B′ | $x_{k+9}$ | $x_0 \lor x_0 \lor x_0$ | $x_3$ | $\lnot x_3$ |

For every natural number k, both formulas have four clauses, six literal occurrences and $2k+73$ bits. Their shortest proofs both take **exactly three lines and 33 bits**. [`profile`](Matched.lean) checks all five equalities. Repeated literals are intentional. The upstream definition represents a clause as a list, so each repetition costs space. This pair concerns the original tapes before simplification.

For each k, choose any deterministic machine, even a different one for each length. If it produces a valid proof on both inputs, [`read_both`](Matched.lean) says each run reaches at least cell $2k+27$, only 46 bits from the end. The two proofs cannot coincide, and the entire first clause is identical. Even choosing the machine based on all five counts together leaves the two runs with the same machine. This is an input-reading lower bound in the sequential tape model.

## What happens if only the proof measure changes?

Let B count the bits on the input tape and S the number of lines of any available parity-resolution proof. A single line can be arbitrarily long. Nevertheless, [`compress`](LineTime.lean) proves that there exists a proof of the same formula over the original variable names, with **exactly S lines**, using at most

$$
S\big((B+2)((B+1)^2+6)+2\big)+1
$$

bits. The bound holds for every coded variable type. Variables outside the formula may be fixed to false. [The shortening lemma from note 175][basis] replaces redundant equations with a bounded selection of equations. The translation keeps the formula’s own clauses intact and preserves the empty line that signals a contradiction.

This is an existence argument. A proof-search machine receives just the formula. Its deadline must hold for every comparison proof. We can therefore use the compressed proof when calculating the deadline, without giving the machine that proof or asking it to compute the compression. Conversely, a list of S lines occupies at least S bits. The proof of [`same_automation`](LineTime.lean) uses the **same machine** in either direction after adjusting the polynomial.

## When the literal count works

The earlier [normalization](../note-174-bits/Names.lean) numbers the variables consecutively and consolidates empty clauses. If L is the number of literal occurrences, the normalized formula takes at most $L^2+7L+3$ bits. [`compact_lines`](LineTime.lean) proves that exactly the same proof line counts are available before and after normalization.

A machine promised only these normalized inputs can be given a time allowance polynomial in literals plus proof lines. The short branch of note 174’s reduction still has a short proof after normalization. On the long branch, a proof printed inside the short deadline would translate back to a proof with too few lines. This proves that such a machine would imply P = NP. For the reverse implication we use [the upstream converse][converse] and the two polynomial bounds above.

| Formula supplied to the machine | Time polynomial in | Result |
|---|---|---|
| Original unary tape | Input bits + proof bits | Equivalent to P = NP by note 174 |
| Original unary tape | Input bits + proof lines | Equivalent, even with the same machine after changing the polynomial |
| Original tape with unrestricted names | Input literals + proof bits | Impossible for every infinite coded name type |
| Original tape with unrestricted names | Input literals + proof lines | Impossible even on four unit clauses |
| Already normalized formula | Input literals + proof lines | Equivalent to P = NP |

The last machine receives and refutes the normalized formula. If the original tape is supplied, someone must still pay to read it. [The equivalences](Equivalence.lean) do not resolve P versus NP. The change to the input budget is a test of how the paper’s wording transfers to a raw tape. The formal definition explicitly counts both bit lengths. The original negative result survives, and Theorem 11.7 is unaffected.

## Reproduction

Use a clean checkout of [the pinned source](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) and Lean 4.34.1. Set AUDIT to the absolute path of the audit checkout. Start in the source root.

```sh
SOURCE="$PWD"
cd notes/000017-index-of-encryption-and-complexity-notes
lake exe cache get
lake build DenseCNF.ProofSearch DenseCNF.ProofSearch.Converse ParityInterpolation.Refutations.Equations Shared.Complexity.PolyTime.Calculus.Matrix
lake env sh "$AUDIT/note-174-automation/replay.sh" "$SOURCE"
```

The [runner](replay.sh) builds [Names.lean](../note-174-bits/Names.lean) and five new modules. It compares all [53 axiom reports](expected.log), of which 33 are new. It uses the upstream machine, parity proof and encoding definitions directly. With the pinned dependencies compiled, LEAN_PATH can also be set directly.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/lifting.tex#L107-L124
[lines]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/prelim.tex#L11-L17
[spec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Statements.lean#L137-L150
[encoding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L93-L128
[rules]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/ParityResolution.lean#L29-L37
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Refutations/Equations.lean#L98-L125
[converse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Converse.lean#L90-L130
