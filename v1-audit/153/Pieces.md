# Note 153 · Can the extra pieces create a false clique?

**No. In fact the reduction preserves the exact number of solutions.** The [paper][paper] uses matchings as vertices. [Lean][piece] uses arbitrary neighbor choices, so several left vertices in one piece may choose the same right vertex. On the graphs used to prove the bound, almost all the choices in a part can have such a collision. The test in Lean makes every one of those vertices isolated.

## Counting the actual cliques

Fix a host $\Gamma$ and a spanning subgraph $X$. Label each left vertex by one of $k\ge2$ parts. A piece has a part label and one host neighbor for each vertex in that part. The exact number of pieces for part $i$ is the product of the host degrees there. It is one for an empty part and zero if the part contains an isolated left vertex.

[Two pieces are adjacent][edges] when their labels differ, all their chosen edges belong to $X$, and **the right endpoints are distinct throughout the union** of those edges. In particular, a collision inside one piece rules out every neighbor, even an empty piece. Vertices unused by the embedding are isolated too.

An unordered $k$-clique contains exactly one piece of each label. Each appears in some pair, so all the chosen edges are present and no two have the same right endpoint. They define a [permutation][matching] since the two sides have equal size. Conversely each perfect matching restricts uniquely to such a clique. Empty pieces with different labels remain distinct. Thus even the [case with extra empty parts][parts] preserves the number of matchings, without a factor of $k!$. The [circuit argument][final] only needs the equivalence of existence.

## A test on the actual host family

Use the [blueprint constructed for Theorem 1.1][hard]. Write $U$ for its number of old types and $D+1$ for its number of [permutation colors][colors]. Here $D\ge3$ since the construction includes the empty move and two directions for every eight-letter word over [eight generators][generators].

At each torus point there are $K=U(2D+1)$ kinds after [splitting][split]. For any integer $q\ge2$ take

$$
k=q,\qquad t=qK,\qquad n=k\,3^t,\qquad \ell=kt=q^2K.
$$

These are the parameters of the [first case in Lean][parts]. The host on $\ell$ vertices per side has [side length $q$ and no padding][number]. Each run of $K$ consecutive numbers beginning at a multiple of $K$ lists all kinds at one point. Taking the first coordinate under the inverse of `finProdFinEquiv` groups indices by quotient on division by $t$. Hence every part contains $q$ whole points.

For each old vertex there are $D$ left links. Link $j$ can choose right port $j$ or $j+1$. Of the $2^D$ lists of choices, only $D+1$ avoid collisions. A choice of the higher port followed by a choice of the lower port repeats the same right endpoint, and those are the only possible repeats. The $Uq$ groups of links in a part are independent in the menu of raw choices. So the fraction of pieces that can have any neighbor is at most $((D+1)/2^D)^{Uq}$, even with every host edge present.

## Why checking only between different pieces would fail

Construct an input $X$ as follows, using indices from zero. Keep every external edge of color zero. For each old vertex join left port $c>0$ to right link $c-1$. It remains to give neighbors to the left links. Normally join link $j$ to port $j+1$, which would give a perfect matching. Change every complete triple of consecutive links starting at $j=0,3,6,\ldots$ as follows.

| Left link | Right ports kept |
|---|---|
| $j$ | $j+1$ |
| $j+1$ | $j+1$ |
| $j+2$ | $j+2$ and $j+3$ |

Every vertex has degree one or two. Each triple is two disjoint three-vertex paths. All remaining components are single edges because color zero is a permutation. For $R=Uq^2\lfloor D/3\rfloor$ triples the maximum matching therefore has size $\ell-R$, where $R\ge\ell/11$.

All neighbors of a repeated right endpoint lie in the same part. Consequently if we tested only for collisions **between** pieces, every choice of one piece per part supported on $X$ would pass. There are $2^R$ such choices. The [actual test][piece] excludes them all. The discrepancy in vertex sets between the two proofs does not change Corollary 5.1.

## Reproduction

Run `python3 -I -B pieces.py | diff -u pieces.log -`. The [checker](pieces.py) compares permutation counts and unordered clique counts over every bipartite input with zero through three vertices per side, for every assignment to two through four parts. The [log](pieces.log) records 51,173 cases, including 44,997 with empty parts. The weaker test gives 3,942 false positives. Four further examples use small permutation families in the same splitting rule and an independent maximum matching computation. These examples do not instantiate the enormous blueprint. The argument above applies to it for every ordering of the kinds and every choice of its permutations.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/consequences.tex#L4-L16
[piece]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/MatchingToClique.lean#L25-L50
[edges]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/MatchingToClique.lean#L78-L111
[matching]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Bipartite.lean#L37-L53
[parts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/Clique.lean#L41-L77
[final]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/Clique.lean#L107-L124
[hard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/LowerBound.lean#L36-L56
[colors]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Explicit.lean#L35-L47
[generators]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Expander.lean#L18-L25
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/DegreeThree.lean#L18-L29
[number]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Explicit.lean#L61-L98
