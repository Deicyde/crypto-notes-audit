# Note 190 · The shortest identity missed by clique saturation

**[Corollary 1.3][paper] survives.** Lean computes a [saturation test][algorithm] on any graph. The proof that this test detects every path [requires chordality][complete]. We checked whether this restriction is necessary at the exact point where the proof uses it.

For a nonchordal graph let $g$ be the shortest length of an induced cycle of length at least four. **The shortest identity word missed by the test has length exactly $2g$.** This already happens with an empty list of subgroup generators. For a square the first miss has eight letters, and for a pentagon it has ten. For chordal graphs no such miss occurs.

Here the input is a literal word in the vertex generators at the [letter subdivision step][spell]. Length means the length there, before any group simplification. The [general reduction][translation] allows a choice of spelling in these generators.

## A false negative on the actual predicate

Let $a_0,\ldots,a_{g-1}$ be successive vertices on the cycle and $a_g=a_0$. In descending order of $i=g-1,\ldots,0$ concatenate the pairs $a_i^{-1}a_{i+1}$. For instance the square gives

$$
d^{-1}a\ c^{-1}d\ b^{-1}c\ a^{-1}b.
$$

Each pair commutes by [the presentation][group]. Swap its two letters and the product telescopes to $a_g a_0^{-1}=1$. This makes the answer to the [subgroup query][bouquet] yes, even with no generators.

Lean's [Identifies][test] requires **every** reflexive [saturated relation][sat] containing the spelling to join the two endpoints with label zero. Here is a relation that does not. A spelling point carries a suffix. Retain just its length $s$. For each $0\le i<g$ place the lengths $2i,2i+1,2i+2$ at the following vectors, respectively, in a separate copy of the integer lattice

$$
0,\qquad -e_{i+1},\qquad e_i-e_{i+1},
$$

where $e_i$ denotes the coordinate vector at $a_i$. Allow arrows between any two lengths in the same triple with label equal to destination minus source in that triple. Also allow every zero arrow between equal lengths. This defines a relation on all the formal points, including ones outside the input.

Each letter removes the first letter of a suffix. The steps from $2i+2$ down to $2i$ have labels $-e_i$ and $e_{i+1}$, exactly as required. Reversal and composition inside each triple hold by subtraction. Two different triples can meet only at $2i+2$, between triples $i$ and $i+1$. Every arrow from a different length into this junction on the first side uses coordinate $a_i$. Every arrow out to a different length on the second side uses coordinate $a_{i+2}$. These are distinct and nonadjacent since the cycle is induced and $g\ge4$. No clique can support both arrows. This also covers the reversed order by symmetry. The saturation rule therefore imposes no further compositions. The endpoints $0$ and $2g$ are in no common triple.

In particular this relation cannot [extend to an action][extend] with exactly those zero identifications. The identity word would force its endpoints to coincide.

## Why there is no shorter miss

Every vertex appearing in a word for the identity occurs at least twice. Sending just that generator to $1\in\mathbb Z$ and all others to zero respects all the commutations, so the two signs must balance. A shorter identity therefore uses fewer than $g$ vertices. Its induced subgraph is chordal, and the word is still an identity there by the [retraction][retract] killing generators outside this set.

Take any candidate saturated relation on the original graph containing the spelling. Restrict to points written in the smaller alphabet and extend label vectors by zero when testing that relation. This gives a saturated relation on the induced subgraph because every clique there is a clique upstairs. The restricted relation still contains the same spelling and all reflexive zero arrows. Apply [chordal completeness][complete] to the identity path on the smaller graph. It forces the required zero identification, which is therefore present in the original relation as well.

Thus the graph condition in the [formal classification][formal] precisely matches the range of this test, even on identity queries. Failure of this particular test does not prove undecidability. [The classification proof][main] uses separate subgroup reductions for the square and for longer cycles. Its [soundness implication][sound] on all graphs runs in the other direction.

## Reproduction and limits

[The extractor](chordal.py) reads the pinned definitions and commutation lemma from Git, checks them against the local files and appends [Short.lean](Short.lean). The [nine Lean checks](Short.log) include the actual word evaluation, length, saturation, spelling and failed identification for any closed walk satisfying the stated adjacency and distance-two conditions. Selecting an induced cycle and proving minimality using upstream chordal completeness are written arguments. This test did not rebuild the whole project.

[holes.py](holes.py) separately enumerates all 33,868 labelled simple graphs on zero through six vertices. On each of the [14,819 nonchordal ones](holes.log) it takes a shortest qualifying cycle and computes the least relation on the literal suffixes by repeated composition. A label between two positions must equal the difference of prefix counts, so it suffices to store endpoint pairs. The closure has exactly the within-triple arrows. This checks one witness per nonchordal graph, not all shorter words.

Use Python 3.10 or later and Lean 4.34.1 with the matching Mathlib on the search path. Set SRC to the pinned checkout.

~~~sh
python3 -I -B chordal.py "$SRC" | lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true --stdin | diff -u Short.log -
python3 -I -B holes.py | diff -u holes.log -
~~~

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/tex/intro.tex#L29-L33
[algorithm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Decidable/Saturation.lean#L147-L168
[complete]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Decidable/Chordal.lean#L126-L147
[spell]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Decidable/Chordal.lean#L29-L43
[translation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Decidable/Chordal.lean#L153-L176
[group]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Definitions.lean#L64-L68
[bouquet]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Decidable/PathProblem.lean#L32-L55
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Decidable/Saturation.lean#L20-L31
[sat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Decidable/Extension.lean#L75-L79
[extend]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Decidable/Extension.lean#L193-L201
[retract]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Background/ArtinGroups.lean#L37-L48
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Statements.lean#L30-L32
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Main.lean#L75-L86
[sound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Decidable/Chordal.lean#L104-L124
