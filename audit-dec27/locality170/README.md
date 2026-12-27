# Note 170 · When does the explicit bound first exceed the formula size?

**The degree-one repair checks out. Its quantitative effect depends on the proof constant.** For the complete Shoenfield system, a degree-one certificate first beats the input’s symbol count at $1/4096$ of the number of holes needed by the degree-two certificate. Repeating the same rule list once changes that ratio to $1/16777216$. In that second calculation the comparison can even succeed, fail at a larger length and then succeed again. Every inference is still available at exactly the same cost. Only the certificate used to lower-bound that cost has changed.

The [numerical remark](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/bounds.tex#L6-L14) after Theorem 11.1, [explicitly outside the upstream Lean statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/README.md#L54-L55), is correct. These tests refine [finding 91](../../pigeonhole/Locality.md) and the [earlier rule-copy comparison](../../model-examples/README.md#note-170--repeating-a-rule-changes-a-proof-constant). They leave the exponent of [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Statements.lean#L20-L29) intact.

## Which degree does the proof need?

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/rank.tex#L18-L23) and [formal definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/Ranks.lean#L40-L45) allow both the substitute literal and its multiplier to have degree $c$ separately. The [paper’s second identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/bounds.tex#L30-L36) uses precisely that permission. Its cross term vanishes because a partial matching cannot use both cells.

The [formal conversion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds/Locality.lean#L90-L110) passes from locality one to degree two. The [sharper proof](../../pigeonhole/Locality.lean) puts the indicator of each failing local view directly into the test space at the original degree. This covers the [functional and onto formulas](../../pigeonhole/Applications.lean) and gives the ordinary formula by clause inclusion. The same change works in [Corollary 11.5](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/bounds.tex#L48-L54). Apply the sharper lemma directly to [locallyTrue_seatInBlocks](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds/Pigeons.lean#L52-L89). With surplus $b$ and $n$ holes, the copied board has $⌊n/b⌋$ holes. Each residual seat is fixed, so the corresponding assignment needs no matching information. This is the [exact witness used in the last reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds.lean#L145-L166).

## Exact first lengths

Follow the [source comparison](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/code/check_examples.py#L98-L115) with $p=2$, depth three, surplus parameter $a=1$ and $n+1$ pigeons in the input formula. Write $H_s=(7·4^s)^6$ and let $S(n)$ be the input’s symbol count. The [explicit estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Statements.lean#L91-L96) exceeds $S(n)$ exactly when some positive integers $s,t$ satisfy

$$H_s≤n,\qquad Cc\,t^4<2^s,\qquad 4n S(n)^2<2^t.$$

Taking $a>1$ only tightens the board condition. The first numeric comparison is at $n=H_j$ for the index $j$ below, for both ordinary and functional pigeonhole formulas. The last column gives the ratio of first lengths.

| Rule constant $C$ | Degree one, $j$ | Degree two, $j$ | Ratio |
|---|---:|---:|---:|
| 1, optimistic comparison only | 49 | 50 | $2^{12}$ |
| 31, paper’s proof for Shoenfield | 54 | 55 | $2^{12}$ |
| 480, Lean’s proof for Shoenfield | 59 | 60 | $2^{12}$ |
| 816, Lean’s proof with the list repeated | 59 | 61 | $2^{24}$ |

In particular, even $H_{49}=7^6·2^{588}$ exceeds $2^{600}$. Degree two is the unmodified formal route. The paper uses degree one. Comparisons changing a single parameter hold the others fixed.

The [ten rules](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege/Shoenfield.lean#L16-L41) on [this basis](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Background/OrdinaryFrege.lean#L15-L27) have sizes 4, 4, 4, 10, 10, 2, 1, 6, 6 and 9. Their sum is 56. The [translation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Background/OrdinaryFrege.lean#L83-L84) leaves these particular formulas unchanged, and [completeness](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Sanity.lean#L23-L30) is proved upstream. The [paper’s proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/rank.tex#L131-L154) permits $R=23$ here and uses $C=R+8$. The [formal rule bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/SmallRank/Lines.lean#L15-L18) adds 23 to the sum. [The next step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/SmallRank.lean#L42-L48) uses $C=6R+6$. Repeating the list once changes this from 480 to 816 while preserving [membership of every rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/ProofSystem.lean#L100-L125).

## The interval in which the comparison reverses

With $C=816$ and $c=1$, the largest permissible $t$ throughout $H_{59}≤n<H_{60}$ is 5155. The comparison wins at $H_{59}$. It has already lost by $n=2^{736}$, still strictly below $H_{60}$. It wins again at every $n≥H_{60}$. The [exact last winning lengths in this interval](counts.log) depend on which clauses are counted.

At fixed $s$ the maximum $t$ stays put while the input size grows. This explains the reversal. The [theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Statements.lean#L91-L96) requires some positive $C$. Since repeating rules does not change the refutations, the original certificate with 480 continues to apply as well. The calculation makes no assertion about the optimal constant, the least proof size, or existence of a depth-three refutation at any particular length.

## How the all-length check works

Count each [positive row](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/prelim.tex#L35-L42) at $2n-1$ symbols and each negative pair at five, using the [formal symbol measure](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/ProofSystem.lean#L33-L38). We test both the paper’s one copy of each pair and both orders as generated by [offDiag](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/Principles.lean#L11-L34). In either case $16n^7≤Q≤4096n^7$ for $Q=4n S(n)^2$ and $n≥1$.

For the seven cases without a reversal, set $L=Cc$. Below the proposed level $j$, a finite check gives $2^s≤L(84s+116)^4$. Thus $2^t≤16n^7$ whenever the degree and board conditions hold. From $j$ onward choose $t=84s+216$ at the largest level fitting $n$. The strict degree inequality persists by induction, since increasing $s$ by one multiplies $t^4$ by less than two. Also $n<H_{s+1}≤2^{12(s+1)+17}$, giving $4096n^7<2^t$. For $L=816$ the same tests cover the ranges below level 59 and from level 60 onward. A separate exact test handles the interval between them.

## Reproduction and scope

Set `SOURCE` to the checkout containing [the audited revision](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). With Lean 4.34.1, Std and Python 3.10 or later, run from this directory.

```sh
sh replay.sh "$SOURCE"
```

[Threshold.lean](Threshold.lean) proves the arithmetic for every positive length, including the four input sizes and the exceptional interval. The [runner](replay.sh) checks [15 axiom reports](expected.log) and rejects warnings and placeholders. The [independent calculation](check.py) reads the pinned sources from Git, counts symbols in the specified rule fragment, verifies the first successes by integer fourth roots and locates the last winning input before the dip by binary search. The rule identification, substitution in the published bound and the corollary’s use of the previous locality lemma are written checks. This run does not recompile the original lower-bound proof.
