# Note 213 · Which subset sums survive cancellation?

**Theorem 1.1 survives the challenge in [finding 85](../../note-213/Climb.md).** In positive dimension, the signed product over **all** positions in the theorem is always zero. Yet there is a choice of **half** the positions whose product has the same nonzero coefficient at *every* target. The choice can avoid any one prescribed position. The two claims concern different products.

## What the proof needs

The [paper][intro] and [Lean statement][statement] use the ring $\mathbb Z/q\mathbb Z$ for $q=p^a$, with $p$ prime and $a\ge1$. Lean [counts repeated columns separately][defs] and allows the trivial case $n=0$. For the rest of this check let $n\ge1$, $G=(\mathbb Z/q\mathbb Z)^n$ and $D=n(q-1)$. The $2(q-1)$ bases have $2D$ positions. The goal is that every target occurs as an ordinary subset sum.

For a set $T$ of positions put $P_T=\prod_{i\in T}(X^{v_i}-1)$ in $\mathbb F_p[G]$. A nonzero coefficient at $X^t$ [witnesses a subset sum][expand]. Cancellation can hide genuine sums. The [overview][overview] leaves out a nonvanishing condition when inferring coverage of a line. The [paper][idea] states it explicitly. In Lean, [periodicity and coverage are separate lemmas][period]. The [main proof][main] uses generating sets and a subgroup criterion. At the relevant step [the level rule][levels] supplies [nonvanishing in the quotient][rule] to `covers_coset`. Nothing requires the whole pool's product to be nonzero.

In fact, in coordinates $z_j=X^{e_j}-1$, the group ring is $\mathbb F_p[z_1,\ldots,z_n]/(z_1^q,\ldots,z_n^q)$. The relations follow from $(X^{e_j}-1)^q=0$, the map is surjective and both sides have dimension $q^n$. Each factor has zero constant term in these coordinates. Thus $P_T=0$ whenever $|T|>D$, including the whole pool. This is also the [length bound used by Lean][olson].

## A paired test in two dimensions

For odd prime powers $q\ge5$, take $q-2$ copies of the standard basis and one more basis $(1,1),(a,-a)$, where $a=1$ or $2$. Call these two pools $A_1,A_2$. The determinant $-2a$ is a unit. Changing $a$ rescales a single vector by a unit. Each pool has exactly $D=2(q-1)$ positions, **half the number in Theorem 1.1**.

* Both signed products vanish. Only degree-one terms of the factors can contribute at length $D$. In the truncated ring the resulting product is $z_1^{q-2}z_2^{q-2}(z_1+z_2)a(z_1-z_2)=0$.
* The standard copies give the square $\{0,\ldots,q-2\}^2$. The four translations are $(0,0),(1,1),(a,-a),(1+a,1-a)$. A translation $(b,c)$ misses $(x,y)$ precisely when $b=x+1$ or $c=y+1$ modulo $q$.
* For $a=1$, to rule out every translation one must rule out the two with second coordinate zero by that coordinate, and the two with first coordinate one by that coordinate. This misses exactly $(0,-1)$. For $a=2$ all four first coordinates are distinct and all four second coordinates are distinct. At least two translations work at every target.

At $q=5$ the two halves fit together into one instance of Theorem 1.1. Among its six standard bases choose four. The table counts assignments to distinct positions.

| Pool in $\mathbb F_5^2$ | Positions | Targets reached | Signed coefficient at each target mod 5 | Fewest assignments to any target |
|---|---:|---:|---:|---:|
| $A_1$ | 8 | 24 | 0 | 0 |
| $A_2$ | 8 | 25 | 0 | 2 |
| $A_1$ and $A_2$ together | 16 | 25 | 0 | 2,076 |
| Four selected standard bases | 8 | 25 | 1 | 1 |

Thus even at the maximum possible length of a nonzero product, a *zero* product alone does not decide ordinary coverage. The [paper's example modulo three][intro] already illustrates a missing target. The comparison here keeps the directions fixed and changes one scale.

## What the nonzero subproduct guarantees

Use the [earlier lift comparison](../../v1-audit/213/README.md) with one extra observation. [Reduce each basis modulo $p$][reduce]. It spans, so each basis gives at least $r$ positions outside each subspace of codimension $r$. Removing any one position still leaves at least $2(q-1)r-1$ outsiders. [Theorem 6.1][forms] therefore [selects][select] $D$ remaining positions $S$ whose linear forms have nonzero top coefficient $c$. The choice may depend on the removed position.

By the [full-length identity][full], $P_S=c\prod_j z_j^{q-1}=c\sum_{g\in G}X^g$. The last equality follows from $(U-1)^{q-1}=\sum_{j=0}^{q-1}U^j$ in $\mathbb F_p[U]$ before substitution. This gives two consequences.

1. Every target has at least $2^D$ representations in the original pool. Assign the $D$ positions outside $S$ arbitrarily and use $S$ for the residual target. With a prescribed selector fixed to either value the same argument gives at least $2^{D-1}$. These count bit assignments. Equal columns may yield the same submultiset.
2. For each target $t$, the unique multilinear polynomial of its indicator on the Boolean cube over $\mathbb F_p$ is
   $$F_t(b)=[X^t]\prod_i\big(1+b_i(X^{v_i}-1)\big).$$
   Its coefficient on $\prod_{i\in T}b_i$ is $[X^t]P_T$. All terms above degree $D$ vanish, and the coefficient on $S$ is $c$ for every $t$. **Every indicator has exact degree $D$**, even after fixing any one bit to zero or one. Fixing it to one simply changes the residual target. The zero coefficient on the entire pool is compatible with all these conclusions.

These are consequences of the existing selection result. They require neither an extra assumption in Theorem 1.1 nor another finding number.

## Verification boundary

Run `sh replay.sh > verified.log && cmp verified.log expected.log` here with Lean 4.34.1 via Elan and Python 3. The [runner](replay.sh) builds in a temporary directory, rejects proof placeholders and warnings, and compares [14 axiom reports](expected.log) and the [enumeration log](expected-python.log).

* [Counts.lean](Counts.lean) proves the signed recurrence equals the alternating Boolean difference, that one extra factor kills constant coefficients modulo $p$, and the count and exact-degree conclusions **conditional** on the specified certificate and, for degree, the upper bound. Extra positions are listed first for counting, which is harmless for commuting translations.
* [Pair.lean](Pair.lean) proves the two translated-square coverage tests for every integer $q\ge5$. Odd prime powers are used above for the basis and group-ring claims. [Grid.lean](Grid.lean) directly checks the signed products and ordinary coverage at $q=5$, including the combined lower bound of 256 by the general lemma.
* [check.py](check.py) independently enumerates the table. Boolean inversion on all 65,536 masks gives 9,500 common nonzero degree-eight coefficients and verifies all 800 target and single-bit choices, with minimum count 616 after pinning.

The group-ring argument, extraction of hypotheses from the upstream results and interpretation of Boolean coefficients are written comparisons. The local checks import Std and each other. They do not rebuild the upstream Mathlib project.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/intro.tex#L5-L19
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Statements.lean#L18-L20
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Definitions.lean#L14-L24
[expand]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture/GroupRing.lean#L51-L63
[overview]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/README.md#L15-L21
[idea]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/idea.tex#L7-L13
[period]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture/GroupRing.lean#L82-L98
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture.lean#L131-L161
[levels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Levels.lean#L74-L101
[rule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture.lean#L36-L75
[olson]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture/Olson.lean#L139-L161
[reduce]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Consequences/SmallBases.lean#L28-L40
[forms]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Statements.lean#L88-L96
[select]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/LinearForms.lean#L115-L139
[full]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Consequences/SmallBases.lean#L51-L102
