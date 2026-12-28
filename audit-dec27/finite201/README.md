# Note 201 · Does the formal optimum have a finite maximizer?

**Yes, for every natural length and every real relative distance.** [Finding 4][earlier] is a difference between the inputs accepted by two definitions. It leaves the two [numbered theorems][main] intact. We checked the maximum, the code bound in logarithmic form and the lower-bound specialization on the [original Lean declarations][statements].

## From a supremum to a maximum

The paper takes the [largest size of a finite sequence][paper]. The [formal LP][defs] takes a supremum over functions on all natural numbers. The [earlier Lean comparison][previous] used finite vectors and proved equality of the two objective sets. That identifies suprema even if no maximum exists. The [rational certificate argument][tail] gives another route to attainment.

[Transfer.lean](Transfer.lean) proves attainment directly for real vectors. Multiply each dual coordinate by the size to clear the denominator. The size is at least one, so this keeps the same inequalities. Summing these unnormalized coefficients evaluates the transform numerator at one. Only the term of weight zero survives, giving $2^N$. The constant coefficient of the numerator is the size, so nonnegativity gives

$$1\le |A|\le 2^N.$$

Each entry lies in $[0,2^N]$. The constraints now describe a closed subset of a finite-dimensional compact box. The vector with its only nonzero entry at weight zero is feasible for every threshold. Its transform has the coefficients of $(1+t)^N$. The continuous objective on this nonempty compact set attains its maximum.

* `maximum` proves that the upstream `LP N δ` is **itself a member** of the finite objective set and dominates every member. This includes $N=0$. No compactness of the infinite function space is assumed.
* `limit_max_iff` rewrites [Theorem 1.1][proof] using a sequence of true finite maxima. The value at length zero has no effect on convergence. The upstream proof also restricts to positive lengths before division.
* `gap_log_iff` rewrites [Theorem 1.2][gap] with the printed logarithm for nonempty codes. The same gap works in both directions, for all codes simultaneously once the length is sufficiently large. For the empty code the formal cardinality inequality is automatic. We use no value of the logarithm of zero. The argument preserves the original distance predicate.

## What erasure forces

An arbitrary feasible extension can have nonzero entries beyond $N$. But the [formal erasure estimate][erasure] already rules them out for **every** witness. Where $w>N$, the [binomial reference][bin] is zero. The relative error bound then requires $|A_w|\le 0$ if $w\ge\delta N$. For a smaller positive index the distance condition itself requires zero. Thus `erased_is_extension` recovers the entire witness by zero-extending its finite restriction. Conversely a finite witness meeting the estimate through $N$ satisfies every additional inequality after zero extension. The equivalence `erasure_finite_iff` retains the exact target size and all quantifiers, including a single error exponent for all sufficiently large lengths and all surviving weights.

There is a second distinction. [Proposition 9.1][prop] in the paper uses two distances sharing a slack $0<\eta<\alpha(k)$ for $0<k<1$. The formal guarantee takes any fixed distance in $(0,1/2)$ and any positive rate strictly below the curve there. The lemma `paper_lower_exact` uses [the branch ranges][branches] and [strict decrease][shape] to specialize it as follows.

| Distance | Rate strictly below the curve at that distance |
| --- | --- |
| $\beta(k)-\eta$ | $R(k)=R^*(\beta(k))$ |
| $\alpha(k)-\eta$ | $1-R(k)=R^*(\alpha(k))$ |

Both distances are positive since $\alpha(k)\le\beta(k)$. Both rates are positive. For all sufficiently large lengths the two **finite** objective sets contain the corresponding exact exponential sizes, so the paper's relative size errors can both be zero. The two witnesses may differ. The threshold length can depend on $k,\eta$.

This answers the scope question for [finding 108][sampled] as well. The guarantee used by the [lower bound][lower] is existence of feasible real sequences. The proof never requires a sampled code to approximate the reference bin by bin. The separate [upper bound][upper] applies to every admissible sequence, hence to each zero extension.

## Replay and limits

Use Lean 4.34.1 through Elan and set `LEAN_PATH` to the absolute search path of built matching Mathlib and its dependencies. From this directory run

```sh
sh replay.sh /path/to/pinned/crypto-notes
```

The [runner](replay.sh) checks the source pin, builds the four declaration dependencies and [FiniteLP.lean][previous], and checks the new file with warnings treated as errors. An optional second argument gives the audit repository root. `USE_CACHE=1` reuses those five dependencies if supplied on `LEAN_PATH`. We used the existing four-module cache, checked the earlier file separately and rechecked the new file in cache mode. Compare [expected.log](expected.log) and [verified.log](verified.log). The nine axiom reports list only propositional extensionality, classical choice and quotient soundness.

The finite maximum theorem is unconditional. The statement comparisons are equivalences. The specialization uses `Branches`, `CurveShape` and `Erasure` as explicit premises, each with a proof in the pinned project. This run checks the transfer and does not rebuild those analytic proofs or establish an interpretation involving a sampled histogram.

[earlier]: ../../v1-audit/201/Review201.md
[previous]: ../../v1-audit/201/FiniteLP.lean
[tail]: ../tail201/README.md
[sampled]: ../../v1-audit/201/Sampled.md
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/intro.tex#L16-L28
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/intro.tex#L49-L59
[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/lower.tex#L5-L9
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Definitions.lean#L16-L37
[bin]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Definitions.lean#L67-L74
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Statements.lean#L42-L63
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Main.lean#L21-L45
[gap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Main.lean#L47-L77
[erasure]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Statements.lean#L58-L63
[branches]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Curve/Shape.lean#L40-L43
[shape]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Curve/Shape.lean#L81-L86
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Erasing/LowerBound.lean#L25-L51
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Ripples/UpperBound.lean#L33-L49
