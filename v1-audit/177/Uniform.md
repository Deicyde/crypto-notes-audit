# Note 177 · Does requiring uniform subsets change either lower bound?

**No. Lean checks both lower bounds after we replace the disputed condition in the proof.** [Finding 57](../../finding-57/README.md) shows that the two tests really disagree. In a [linear-length semantic refutation](Forced.md), deleting even one of the relevant lines breaks the remaining proof, whatever earlier premises one tries. Nevertheless the proof of the lower bounds goes through with either definition. The two proofs can keep different rows.

The [authors disclose the change][disclosure]. The [paper][paper] requires a nonempty subset whose members have equal weight. The [original definition][lean] allows any probability distribution supported on the eligible rows. We rechecked the implication by building two versions of the proof, keeping the game and the numerical conclusions fixed.

## What the second proof changes

1. **Use an actual subset.** [UniformRows.lean](UniformRows.lean) requires a finite nonempty set $S$ of eligible rows. For a prescription on unpinned vertices, the probability is the number of matches in $S$ divided by $|S|$. This is also the content of the checked lemma `fraction_of_rows`. An unequal weighting cannot witness this definition.
2. **Construct the subset.** The maximizing argument in [Lemma 4.1][lean] conditions the uniform law on an event of positive probability. We identify its law with uniform sampling on the [filtered finite set][conditional]. The choice of a minimum-score row now ranges over that set. There is no conversion of an arbitrary weighted witness into a uniform one.
3. **Retain the given pins.** The [paper’s extension lemma][extension] asks for safety on the original vertices **and** the additional vertices requested for the chosen row. The [original Lean interface][original] packages the state existentially and reports safety only on the request. Our [replacement](FixedState.lean) takes the specified state, returns a pair agreeing on the old row and column entries, and proves safety on the whole union. The original interface follows by taking a subset. We use this implication in the rest of the proof.

In the [shift test][shift] the lowered row specifies labels on the pins. Its own score need not be high. The members of $S$ carry that requirement. Any legal partial shift extends to a full template by keeping all other labels unchanged. For the empty shift set, choose the original template and $t=1$. A score function given only on a nonempty pool can be extended to all rows without increasing its range by repeating an existing value. An empty pool has no exceptions.

## What reached the main claims

| Result | What Lean checked in each version |
| --- | --- |
| [Theorem 3.4][many] | For **every** admissible game, a covering diagram of at most $2^{w-3}$ nodes has a row score with more than $R$ values. No premise about which rows survived appears in this theorem. |
| [Cutting planes][cp] | The score bound gives the refutation lower bound. The short ordinary proof and the lower bound hold together for the same standard formula. Right sides are unrestricted in the lower bound. |
| [Monotone circuits][circuit] | The same game theorem bounds small-range real circuits and Boolean circuits. Proposition 5.6 includes the upper bound for the real circuit as well. |

**Scope of the replay.** Theorem 3.4, the standard formula separation and Proposition 5.6 were checked without extra hypotheses. For the [final statement of Theorem 1.1][main1] our [numbering step](Numbering.lean) takes as a premise that the numbered standard formulas can be printed in polynomial time with the size guarantees of `ExplicitCNFs`. For [Theorem 1.2][main2] it takes `GameExplicit`. Upstream proves these separately using the [enumeration and evaluation code][explicit]. We did not rebuild that machinery. Neither premise includes a refutation or circuit lower bound.

A [separate integer check](Crossover.md) finds the first $w$ where the two displayed proof-length estimates separate, using the exact formal gate count. This finite comparison uses the written inequalities and Python arithmetic. We stopped an additional Lean calculation for $w=138$ before it completed, so that comparison is outside the Lean replay.

## Evidence

The [original](Original.log) and [uniform](Revised.log) transcripts print the two definitions and the theorem types, show selected dependencies and report the axioms of 57 and 60 declarations respectively. Both routes pass through the shifting lemma, extension lemma and Theorem 3.4. Only the second reaches `uniform_part` and `extend_fixed`. The [trace](Trace.lean) follows constants used in declaration values in the LargeCoefficients namespace. The trace is limited to those routes.

The [collector](collect.py) reads 69 pinned source files, groups the common prerequisites, and builds separate versions of the argument. For Main it takes the relevant proof sections with the explicitness premises above. Use Python 3.10+, Lean 4.34.1 and an absolute LEAN_PATH for the [pinned Mathlib][lake] and dependencies. From this directory the [replay script](replay.sh) checks both versions with warnings treated as errors and compares all four transcripts.

```sh
sh replay.sh /path/to/crypto-notes
```

[disclosure]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/README.md#L46-L54
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L7-L29
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/SpreadRows.lean#L14-L64
[conditional]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Uniform.lean#L11-L47
[extension]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L82-L94
[original]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Extension.lean#L163-L186
[shift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Shifting.lean#L13-L34
[many]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L68-L123
[cp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Separation.lean#L40-L63
[circuit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Main.lean#L108-L125
[main1]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Main.lean#L30-L54
[main2]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Main.lean#L127-L149
[explicit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Explicit.lean#L130-L167
[lake]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lakefile.toml#L5-L13
