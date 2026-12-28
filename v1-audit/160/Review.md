# Note 160 · What finding 92 changes

**The missing case is the restricted-input remark after Lemma 9.2.** [Theorem 1.3(b)][intro] concerns QBF with arbitrary quantifier prefixes. [The remark][remark] says the same time bound holds even for strict alternation and at most three literals per clause. [Upstream lists the omission][disclosure]. The paper supplies a circuit argument, and its numbered theorem survives.

## Can the original theorem be applied directly?

Let $R$ be the language of true closed formulas satisfying both restrictions, with every other string rejected. Take the true closed formula

$$
\exists x\,\exists y\;(x\lor y).
$$

Its only clause has width two, but the two binders are both existential. It belongs to QBF and lies outside $R$. Thus $R$ fails [the agreement hypothesis][agreement] of the [stronger upstream theorem][old]. The unrestricted lower bound alone gives no answer for $R$.

The [sanity check][sanity] on repeated variable names is a different case. It allows more inputs while retaining agreement on all closed formulas.

The same problem occurs in the original construction. The [last column][column] contains consecutive existential binders at every actual size, as [verified on the referee alphabet][alphabet]. A correct decider for $R$ rejects that whole image. For every yes-input the unmodified reduction would therefore deliver a wrong answer. This argument concerns the specific printer, since the [statement of the reduction][reduce] permits other witnesses.

## Does the repair prove the right claim?

The [audit printer][print] explicitly produces an alternating prefix and short clauses while preserving truth. The [sparse reduction][sparse] makes the final prefix existential-first and targets arbitrarily large lengths. Every resulting formula is allowed by the remark. A solver for all the promised inputs must solve these, even though it may behave arbitrarily elsewhere. The same reasoning works if only one of the two restrictions is imposed, since the reduction already meets both.

The [composition][composition] charges the solver only on actual outputs. For $0<\varepsilon<1/3$ the exponent for the solver after composition is strictly below the hierarchy threshold, with slack

$$
(4/3-\varepsilon/2)-(4/3-\varepsilon)(1+\varepsilon/4)
=\varepsilon/6+\varepsilon^2/4>0.
$$

The printer’s own exponent $1+\varepsilon/4$ is smaller than the same threshold. The proof applies to all such real $\varepsilon$. It uses the [binary encoding][encoding], which permits unused binders. It makes no claim about failure at each individual length.

## Direct check on the bits

The rejected example and the legal formula $\forall x\,\exists y\;(\neg x\lor y)$ both have 37 bits using names 0 and 1 in the [pinned format][format]. Both are closed and true. A change of encoding length cannot explain the difference. Run **python3 -B words.py** to reproduce the [transcript](words.log). The [script](words.py) writes and reparses the 16 choices of binders and literal signs in this family, then evaluates the [clauses][clause] under both quantifiers. Twelve are true and eight are true with the restrictions. The general time bound depends on the proof above.

## Checking the implication

The earlier [promise proof](../../audit-dec27/strict160/PromiseUse.lean#L15-L53) quantifies over every language agreeing with QBF on all sufficiently long restricted inputs. Set the cutoff to zero and the language to $R$. For every promised input $x$, the condition $x\in R$ reduces to $x\in\mathrm{QBF}$, so this instantiation gives the restricted language bound directly. The [first-bit result](../../note-160-strict/Sparse.lean#L151-L162) already rules out even a solver with no time bound off the promise. No claim about a solver's speed follows merely from the 37-bit example.

## Completed Lean checks

Both additional runs finished. [Exact.lean](Exact.lean) checks the two-existential example on the upstream encoding, proves that the restricted language violates the upstream agreement premise, then proves its time lower bound for every real $0<\varepsilon<1/3$. The last implication uses the audit’s result on restricted inputs with cutoff zero. The [nine dependency reports](Exact.log) list only propositional extensionality, classical choice and quotient soundness.

We also tested whether the repair simply relied on the unrestricted conclusion. [Dependencies.lean](Dependencies.lean) follows constants used in the types and bodies of declarations, starting from each of the two versions of the multitape and RAM conclusions. The audit proofs reach the sparse reduction through the new printer. Neither reaches the original numbered lower bounds or any of four selected steps in the original reduction. Conversely, the two upstream proofs reach the original reduction and avoid the five selected steps of the new printer. Each excluded name must exist in the environment, so an absent module cannot make the test pass. The [log](Dependencies.log) records all four checks. The arguments share background results, including machine definitions and hierarchy tools.

Follow the [earlier build instructions](../../audit-dec27/strict160/Recheck.md#reproduction), replacing the last command with **lake env sh "$AUDIT/v1-audit/160/replay_review.sh" "$SOURCE"**. The [runner](replay_review.sh) builds the earlier audit modules by default. For these two runs we used Lean 4.34.1 with the retained modules from the earlier replay, checked that the source for the sparse reduction and promise proof matched the public files, and compiled each extension with the promise proof. Set **USE_CACHE=1** only with those built dependencies on the Lean search path. These runs did not rebuild the upstream project or the entire earlier audit.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/intro.tex#L34-L43
[remark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/qbf.tex#L20-L37
[disclosure]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/README.md#L47-L54
[agreement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Reduction.lean#L53-L58
[old]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound.lean#L38-L52
[sanity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Sanity.lean#L311-L317
[column]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Instance.lean#L54-L63
[alphabet]: ../../note-160-strict/OriginalShape.lean#L175-L179
[reduce]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Reduction.lean#L29-L52
[print]: ../../note-160-strict/PrintStrict.lean#L47-L62
[sparse]: ../../note-160-strict/Sparse.lean#L43-L95
[composition]: ../../note-160-strict/Partial.lean#L23-L47
[encoding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L84-L106
[format]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L25-L137
[clause]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CNF.lean#L9-L22
