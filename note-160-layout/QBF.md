# The QBF lower bound survives arbitrary layout rules

The general simulation in [note 160](README.md) loses a necessary hypothesis if the packing rule can take arbitrarily long to compute. The same change to its QBF lower bound has a different outcome. **Even granting both layout choices for free, including uncomputable choices, does not give a sufficiently fast QBF solver.**

The distinction matters because the original [proof of the lower bound][original] explicitly computes both layout parameters on the reduced instance. That step is unavailable in the larger machine class. The proof below replaces it. The [published statement][spec] stays valid as written.

## Exact guarantee

Fix a uniform RAM processor R. At every length n let w(n) be its word width and k(n) its input bits per cell. Keep the original [input-fit conditions][model] 1 ≤ k ≤ w and n ≤ k(2ʷ − 1), and require w to grow more slowly than every positive power of n. The functions depend on the length alone. No algorithm for either one is required.

Fix any 0 < ε < 1/3 and any constants C and M in the natural numbers. [thin_errors](Thin.lean#L82-L96), in the namespace `SizeDepth.GuessedPacking.Domain`, gives a closed formula x in the single family below, of length L ≥ M, and a time

    t ≥ C ⌈L^(4/3−ε)⌉ + C

when the low bit of the processor's state is wrong. This is the negation of the paper's requirement that the answer be correct **from the deadline onward**. It does not force an error at the exact deadline. Different choices of C and M can give different formulas.

[The textbook version](Thin.lean#L98-L118) fixes a program, a subpolynomial width schedule and an empty stream of random words. Each input bit occupies one cell. There is an arbitrarily long promised formula for which the program fails to halt by the deadline with exactly the correct singleton output, either [0] or [1]. A late answer suffices for that failure.

The solver can behave arbitrarily on all other inputs, even other closed formulas. [The total-language corollary](DomainBridge.lean#L122-L132) also covers any language agreeing with QBF on closed formulas.

## How much of the formula can vary?

Start with an arbitrary closed formula whose encoding has length m. Choose an integer B ≥ m and let L = 4B + 11. Add a single unused existential quantifier with variable name 2ʳ, where r = (4B + 3 − m)/2. The original encoding has odd length. The new word is exactly

    1110  (10 repeated r times)  11000  (the original encoding without its first bit)

For the fixed family with parameter N, require B ≥ 16(N+1)(m+1). [FreshPadding](FreshPadding.lean#L105-L180) proves that the name is fresh, the formula is closed, its length is L and its truth value is unchanged. [TimedPad](TimedPad.lean) checks the time cost of writing the new word.

At any one length, B is determined by L. Every word in the family begins with 1110 followed by at least 2B − ⌊B/(16(N+1))⌋ copies of 10. The [remaining suffix](PaddedFormat.lean#L38-L84) has length strictly below L/(4(N+1)). Taking N = 24 fixes more than 99% of the bits.

For the stronger, single family `Thin`, set

    N(L) = floor(max(0, floor(log₂ L) − 9) / 2).

This same rule works simultaneously for all the exponents, machines and cutoffs above. Only O(L/log L) bits can vary at any permitted length. [The reduction](Thin.lean#L19-L80) multiplies an upper bound on the original output length, enlarged by M, by a logarithmic factor. This keeps the exponent slack needed by the proof. Each stage can choose its own bound, but all stages land in the same family. There is no claim about the density of errors within that family.

## Where the layout information comes from

1. **Fix the output length.** For every language in alternating time nᵃ and every q > a > 1, [construct a reduction](DomainBridge.lean#L10-L75) to closed QBF in time O(nᑫ). The padding makes the output length depend only on n. Thus one pair of layout values suffices for every input of that length. [The stronger version](Thin.lean#L35-L80) also meets the shrinking-suffix condition and the independent cutoff M.
2. **Read proposed values from the input.** Starting from the right, count runs of zeros separated by ones. Two runs propose the width and packing for a stage. The [reader](SlotsMachine.lean) is a fixed machine for each field. The [simulation](DomainTrial.lean#L35-L160) caps the proposed width by an independently chosen bound and caps packing by the resulting width. It always fits the time budget. Correct proposals on promised images preserve the answer. Wrong proposals can yield either answer.
3. **Keep the fields separate.** A [universal computation](PairEnd.lean#L10-L30) U runs the machine described by a prefix on the entire input for n³ + n steps. For any fixed quadratic-time function f, U agrees with f on every sufficiently long extension of one description. Start with an alternating language Y that negates the proposed QBF answer on U(x), reserving the first two fields. U need not always print a valid formula.
4. **Reduce the exponent.** Each [later stage](DomainStage.lean#L58-L97) uses a fresh pair of fields, reduces the preceding language to promised formulas, and preserves the answer when the fields match. For c = 4/3 − ε, the factor (3/4)c is strictly below one. [Iterating](PairEnd.lean#L171-L202) yields an alternating linear-time language Z agreeing with Y whenever all the later fields match on a sufficiently long input.
5. **Choose one input after the reduction is fixed.** Reduce Z to promised QBF by a quadratic-time f of fixed output length per input length. The required first pair is now known mathematically. At sufficiently large n the description prefix for f and all field pairs fit together because there are only finitely many fields, each of sublinear length. Fill the space between them arbitrarily. On [this input](DomainStage.lean#L99-L129), U(x) = f(x), so the first simulation used a promised formula. All comparisons now hold at once.

This would give Z(x) = Y(x) = ¬QBF(U(x)) = ¬QBF(f(x)) = ¬Z(x). The contradiction requires existence of one such input. No simulator has to recognize the promise or compute the right fields.

## Check the proof

The [replay instructions](README.md#reproduction) cover the full dependency chain. [DomainTextbook.lean](DomainTextbook.lean) proves the version for each fixed N. [Thin.lean](Thin.lean) gives both machine models for N growing with L. The exact-length reductions strengthen the earlier [minimum-length check](../note-160/README.md#follow-up-on-finding-47) using new padding. They do not assume that every reduction satisfying the original statement has a minimum output length.

[original]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/LowerBound.lean#L90-L108
[spec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Statements.lean#L44-L68
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L132-L158
