# Note 190 · An extra answer can spoil the encoding without making membership decidable

**Theorem 1.1 needs less than either orbit construction supplies.** Assume a fixed finite network whose forward visits to the marked positions on one line encode an undecidable set. Keep the network’s partial injection and the line’s single output. Then the subgroup obtained by the paper’s construction still has undecidable membership, **even if the backward orbit introduces infinitely many extra marked positions**.

This qualifies [finding 100](../../v1-audit/190/README.md). In its modified network the word corresponding to 1 is indeed a false positive for the specified list. That refutes exact agreement for that word encoding. It cannot make membership in the modified subgroup decidable. One membership query followed by a search in two directions recovers the original list.

## What the two sources require

[Proposition 5.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/tex/one-relator.tex#L31-L35) asks for a line of type (1,1) with all positive and negative iterates and a specified set of visits. The [paper’s construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/tex/one-relator.tex#L96-L101) keeps the backward orbit inside another gadget. The [Lean definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Orbit.lean#L8-L23) instead requires no predecessor at the starting point. Both give the exact set of answers.

[Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Statements.lean#L15-L22) asks whether the stated group has [one finitely generated subgroup with undecidable membership](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Definitions.lean#L27-L40). The group and subgroup are fixed before the test word. The [proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/SquareRoot.lean#L104-L112) uses the exact encoding as a sufficient condition. We checked the effect of removing the restriction on backward visits while keeping all forward answers.

## What the group actually tests

Write o = (L,1), with L a line with one output. Put K equal to the loop subgroup of the [finite drawing](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/DoubleCoset.lean#L17-L44). For any integer N,

> a^(N−1) belongs to K⟨t⟩ exactly when o and (L,N) are connected after forgetting edge directions.

For the forward implication, use the [completed action](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Action.lean#L86-L107). If a^(N−1) = h t^j with h in K, then h fixes the base point, and a^(N−1) moves it to (L,N) at level zero by the [line and loop identities](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/DoubleCoset.lean#L92-L107). Every step of t projects to a network step or stays in place. For negative j follow those steps in reverse. This proves connectivity without any assumption about a predecessor.

For the converse, each [directed step forces t](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/DoubleCoset.lean#L60-L83) in the drawing. A reversed step forces its inverse by path reversal. Compose the forced paths, cancelling the intermediate ways to points. The resulting loop at L has label t^j a^(1−N) for some signed j. Its inverse gives a^(N−1) in K⟨t⟩. This is the same calculation as the [last implication of the source proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/DoubleCoset.lean#L127-L140).

The [ladder identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/SquareRoot.lean#L79-L88) transfers this equivalence to the finitely generated subgroup H in the [one-relator group](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Definitions.lean#L52-L62). For the designated position N = 2^n the query is the word g s⁻¹ g⁻¹ s with g = a^(2^n−1), interpreted in that group. The word is computable from n, even though it can be long.

## Two different conclusions

The [transition is a partial injection](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Networks.lean#L66-L77). On an undirected walk every change of direction immediately retraces an edge, by uniqueness of both predecessor and successor. Cancel those steps. A point lies in the component of o precisely when it is forward or backward reachable.

Let F contain n when (L,2^n) occurs forward, allowing zero steps. Let B contain n when there is a **positive-length** forward path from (L,2^n) to o. Let C be the set of n giving a yes answer for the word above. The equivalence just proved says C = F ∪ B.

* **Exact answers.** The original encoding is correct for all n precisely when B ⊆ F. Only the queried powers of two matter here. The stronger [statement about all integer N](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/DoubleCoset.lean#L127-L149) tests the same inclusion on every marked integer. For the actual Lean construction B is empty.
* **Undecidability.** Suppose F is undecidable. It is infinite, so the forward orbit cannot return to o in a positive number of steps. A return would force a finite periodic orbit. Hence F and B are disjoint. Both are computably enumerable. Indeed, for this fixed network the [valid ports](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Networks.lean#L16-L50) form a finite lookup table, and moving along a wire uses integer quotient and remainder. Out-of-range wire values are irrelevant. Finite paths in either direction can be enumerated.

If C were decidable, reject every n outside C. For n inside C search both directions in parallel, accepting a forward visit and rejecting a strict backward visit. Exactly one of these searches succeeds. This would decide F. Equivalently, the complement of F is the union of the complement of C and B, so it would be computably enumerable as well. Thus even the restriction to these special words is undecidable. This proves the required conclusion for H.

## A single transformed word also suffices for the halting example

There is an additional check for the particular [halting set chosen in the source](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/SquareRoot.lean#L90-L102). Let F consist of program indices that halt on zero. For any computably enumerable predicate P, use the fixed-point theorem with a parameter to compute from n an index f(n) satisfying

> f(n) halts on zero if and only if P(n) or B(f(n)).

The program runs the two semidecisions in parallel. If B(f(n)) held, the program would halt, putting its index in both F and B. This is impossible. Hence f(n) always avoids B, and P(n) holds exactly when f(n) belongs to C. Use the same ladder word with f(n) in place of n. This is a many-one reduction, with no search after the answer. It does not preserve the literal untransformed correspondence claimed for the original network.

## Reproduction and scope

[Criterion.lean](Criterion.lean) verifies the two directions of the group calculation under explicit projection, drawing and cancellation laws. It also proves the component split, the criterion for exact agreement, and disjointness for infinite forward orbits. [Separation.lean](Separation.lean) proves the computability argument. [Join.part](Join.part) combines those results for an infinite orbit with computably enumerable forward and strict backward tests. [Complete.lean](Complete.lean) proves the index transformation using Mathlib’s program enumeration.

The application of the abstract drawing laws to this group, the enumeration of finite paths, infinitude from undecidability and the transfer through the ladder are written arguments. The replay imports Mathlib. It does not build the upstream group development or mechanize the modified network from finding 100.

Set `SOURCE` and `AUDIT` to absolute paths to the pinned source and this repository. Use the pinned Mathlib environment.

```sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake env sh "$AUDIT/audit-dec27/guard190/replay.sh"
```

The [runner](replay.sh) checks a [single assembled input](assemble.sh), rejects proof placeholders and warnings, and compares all 26 axiom reports with the [recorded log](expected.log).
