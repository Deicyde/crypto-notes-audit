# Note 193 · Which quotients does the construction rule out?

**The same construction gives an infinite word-hyperbolic group with no nontrivial sofic image.** We choose the specific involution $\zeta$ of Theorem 1.1 in the proof of the finite-quotient corollary. Moreover, for the presentation below, permutations approximately satisfying its relations can be repaired by replacing every generator with the identity. Using normalized Hamming distance, the largest change to any generator is at most $74918/119$ times the largest relation error. We also obtain an averaged bound and reduce the number of copies used in the construction.

These are further deductions from the pinned sources. We found no defect in [Theorems 1.1 or 1.2][intro]. There are three different groups here.

| Group | What follows |
|---|---|
| $E$ in Theorem 1.1 | Every homomorphism to a sofic group kills $\zeta$. |
| $\Lambda=E/\langle\zeta\rangle$ | Every such homomorphism factors through this group. Its own soficity and residual finiteness remain unsettled by these arguments. |
| The amalgam $H$ below | Every homomorphism to a sofic group kills all of $H$. It contains a copy of $E$, so it has torsion. |

The [paper][related] discusses other work on groups without nontrivial sofic quotients, including a torsion-free example. We claim no priority. The test here is whether the note's own proofs suffice.

## The element must be chosen deliberately

Fix a subset $I$ of the field with $2^{15}$ elements and a spanning tree $T$ of the complex, as required by [the construction][source]. The [paper's presentation][presentation] and its [Lean version][source] impose a central involution and a triangle relation for each of the $2^{112}$ triangles. The [main proof][main] uses a separate proof that $\zeta\ne1$. The [formal statement of Theorem 1.1][stat] by itself says that the whole group fails the soficity test and that finite-index subgroups contain this element. It does not state what happens in infinite sofic images.

The key is the quantifier in [`Relations.not_sofic`][obstruction]. It works in **any** group with [these three families of relations][relations] and a nonidentity marked element. If $f:E\to Q$ is a homomorphism, the images of the [actual generators][actual] satisfy the same equations. If $f(\zeta)\ne1$, the lemma proves that $Q$ is not sofic. This argument does not require $f$ to be injective or surjective. The [kernel description][kernel] gives the factorization through $\Lambda$.

The [finite-quotient proof][recipe] chooses *some* nonidentity element in the intersection of the finite-index subgroups. Its type supplies no guarantee about infinite sofic targets. We use its argument with $z=\zeta$ explicitly. No conclusion about every possible existential witness is needed.

## How the second group is built

Take $S$ to consist of the distinct nonidentity elements represented by $\zeta$ and the edge generators in $E$. Put $m=|S|\ge1$. Use the same presentation of $E$ with names identified according to their elements in $S$ and trivial names deleted. This preserves the group. The old presentation maps onto the new one by substitution, while evaluating the new names in $E$ gives its inverse on the original generators. Tree relators become tautologies. This is an existence argument and does not require an algorithm to recognize every coincident name.

In the [construction][words] the copies occupy two sides $b\in\{0,1\}$ and factors indexed by $i$. On each side take the free product of these copies of $E$. The $D=2m$ word types are $d=(b,s)$, with $s\in S$. For each start $i$ set $i_0=i$ and use the five factor positions $i_0,\ldots,i_4$ of type $d$. Equate the words
$$
 s_{b,i}\,z_{b,i_1}z_{b,i_2}z_{b,i_3}z_{b,i_4}
 =
 z_{1-b,i_0}z_{1-b,i_1}z_{1-b,i_2}z_{1-b,i_3}z_{1-b,i_4}.
$$
Here $z_{b,i}$ is the copy of $\zeta$. We use the explicit factor positions in the proof of `exists_words`, namely $i_k=i+k^2 e_d$ on $(\mathbb Z/15)^D$, or the smaller construction below. In particular $i_1=i_4$ in the first construction. Distinctness of the five positions is unnecessary.

[The overlap conditions][overlap] give [free subgroups][free] for the amalgamation. [Injectivity and hyperbolicity][hyper] apply since the index sets are finite, the word family is nontrivial, and the letters lie in the chosen generating set, to which [generator independence][gens] applies. Each copy of $E$ embeds. It is infinite since a finite group cannot have a nonidentity element in every finite-index subgroup. The amalgam is therefore infinite too.

For any homomorphism from the amalgam into a sofic group, restrict to each copy. Every $z_{b,i}$ dies by the argument above. Each displayed equation now kills $s_{b,i}$. [The copies generate][generate], proving the claim.

## How approximate actions behave

Use normalized Hamming distance on a common finite nonempty set of $n$ points. Assign any permutations to the generators, with no assumption that the equations hold exactly. Within a copy let $a$ be the error in $\tau^2=1$ for the permutation $\tau$ assigned to $z$. Let $b_0$ be the average error in the commutations over the three edge incidences of every triangle, and $h$ the average triangle error. Trivial edge names are assigned the identity. Write $u$ for the fraction moved by $\tau$. We claim
$$
 119u\le119a+2048(h+3b_0). \tag{1}
$$

This uses the [inequality in Theorem 6.1][count] and its [proof][dimension] in its original form, including both possible counts of the same failed lift. The [stronger rank estimate](../../v1-audit/193/Union.md) is unnecessary.

* Let $P$ be all points on two-cycles of $\tau$, so $|P|=(u-a)n$. For each edge permutation $\sigma$, use the [full-pair correction](../../v1-audit/193/README.md) to obtain a permutation of $P$ commuting with $\tau$, changing at most as many points of $P$ as there are commutation failures in the entire set.
* To verify the correction, equally many arrows of $\sigma$ go out of $P$ and come in. For either direction, if a crossing at $x$ commutes, the crossing at $\tau x$ has the same direction and fails to commute. Otherwise two successive commutations and injectivity give $x\in P\iff\sigma x\in P$. Thus the two crossing directions together supply at least as many failures as there are outgoing arrows. Inside $P$, commuting arrows come in whole pairs. Keep those and match the leftover pairs arbitrarily. This removes the unpaired-point term in [the general bound][pair] precisely because we use all two-cycles.
* Invert all assigned permutations as in [the source][invert] to match the order in [the lifted path][paths]. This preserves all three defect counts and the two-cycle set. On one triangle each edge correction costs at most its original commutation failure count, since corrected prefixes permute $P$. Summed over all $g_0=2^{112}$ triangles, at most $g_0 n(h+3b_0)$ points counted with multiplicity fail the corrected products. Each failed lift disagrees at both points of its pair. If $L$ counts distinct failed lifts, then $M+D_{\rm lamp}\le2L\le g_0 n(h+3b_0)$. The dimension bound gives $119g_0 |P|/2\le1024(M+D_{\rm lamp})$, proving (1). Empty $P$ gives (1) directly.

Now let $A,B,T$ be the averages of $a,b_0,h$ over copies. Let $R$ be the average error of the two-sided equations over copies and $s\in S$. Write $Z$ for the average fraction moved by the marked elements, and $W$ for the average over all generator names of the amalgam. Then
$$
 W\le R+9Z,\qquad
 119W\le119R+1071A+55296B+18432T. \tag{2}
$$
Indeed, evaluate products from right to left. If all nine marked letters fix a point and the two sides agree there, the leading generator fixes it too. For each fixed $s$ and each of the nine positions, the map from the starting copy to the copy used at that position is a bijection. The destination side determines the starting side, hence the word type, and the index shift is a translation. This proves the first inequality by averaging, even with repeated positions. The second follows from (1).

Equation (2) gives an ordinary mean-error statement if the four families are sampled in the indicated proportions, uniformly within each family. Equivalently, use a finite multiset of relators with these relative weights, repeating as needed. All have length at most ten. The weights sum to $74918$. Thus the mean distance to the all-identity assignment is at most $74918/119$ times the weighted mean relation error. For the **maximum** version, use the largest individual defect $\epsilon$ in (1) for every copy. Each marked permutation moves at most $(8311/119)\epsilon$ of the points, so each generator moves at most $(1+9\cdot8311/119)\epsilon$. No weighting is needed for this version. In either case the repaired action on the same points is exact. We make no claim that the factor is sharp.

## How many factors are necessary?

The source uses $15^D$ factors on each side. For the particular [`Words` conditions][overlap] with a nonempty factor set and every type starting at every factor, the exact minimum is **$8D+1$**. With $N$ factors, the $DN$ words each use four consecutive pairs. No pair may repeat, in either direction, and consecutive positions must differ. Thus $4DN\le N(N-1)/2$.

Number the types $0,\ldots,D-1$. On $\mathbb Z/(8D+1)$ start at $i$ and take the successive steps
$$
 4d+1,\quad4d+2,\quad4d+3,\quad4d+4.
$$
Every directed consecutive pair determines its step, hence the type, syllable and starting position. The reverse has difference outside $1,\ldots,4D$. This proves both overlap conditions. All the reindexings above are still bijections. By the [field and group counts][sizes], there are $2^{112}$ triangles. Each [edge has $2^{16}$ pages][pages] and there are three edge types, so $m\le3\cdot2^{96}+1$. The smaller presentation has $2(16m+1)m<2^{201}$ generator names. This minimum concerns this word pattern only. It is no lower bound for arbitrary presentations.

## Reproduction and scope

Run `sh audit-dec27/sofic193/replay.sh` with Lean 4.34.1 to reproduce [27 axiom reports](expected.log).

* [Collapse.lean](Collapse.lean) checks the exact cancellation step on arbitrary target sets, the source's torus translations including the side flip, their action on finite sums, the pointwise and averaged nine-letter bounds, the two-cycle crossing argument, and the numerical steps of (1) and (2). It uses counts before division. In `local_bound`, $B$ sums the **three** edge incidences per triangle.
* [Cyclic.lean](Cyclic.lean) checks the alternative shifts for arbitrary $D$, cancellation and surjectivity, recovery of all three indices, exclusion of reverse pairs, the minimum from the pair count, and the numerical generator bound.
* The transfer to the pinned group and its sofic images, the presentation argument, the construction of the permutation matching, the lifted-path estimate, the combinatorial injection behind the pair count and the application of upstream hyperbolicity and dimension results are written deductions. We did not rebuild those Mathlib modules. [The previous geometry review](../../v1-audit/193/Metric.md) covers the metric and the passage to finite covers in Theorem 1.2. The present check uses the approximate-cover estimate on the way to Theorem 1.1.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/intro.tex#L13-L29
[related]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/related.tex#L9-L18
[presentation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/extension.tex#L10-L20
[source]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Construction.lean#L109-L150
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Main.lean#L19-L30
[stat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Statements.lean#L16-L36
[obstruction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/SoficApproximations.lean#L82-L116
[relations]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/CentralExtension/Relations.lean#L7-L11
[actual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/CentralExtension.lean#L20-L44
[kernel]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Statements.lean#L78-L81
[recipe]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/NoFiniteQuotients.lean#L48-L75
[words]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/NoFiniteQuotients.lean#L22-L46
[overlap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/NoFiniteQuotients/SmallCancellation.lean#L66-L88
[free]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/NoFiniteQuotients/SmallCancellation.lean#L109-L125
[hyper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/NoFiniteQuotients/Amalgam.lean#L118-L134
[gens]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Hyperbolicity.lean#L88-L97
[generate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/NoFiniteQuotients/Amalgam.lean#L59-L86
[dimension]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/CoverCount.lean#L20-L48
[pair]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/SoficApproximations/Pairs.lean#L62-L108
[invert]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/SoficApproximations.lean#L50-L56
[paths]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/extension.tex#L24-L46
[pages]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Complex/Group.lean#L68-L99
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Statements.lean#L95-L101
[sizes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Complex/Group.lean#L16-L33
