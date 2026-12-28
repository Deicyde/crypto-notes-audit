# Note 219 · What happens when a shortest path leaves a common face?

**Theorem 1.1 survives.** Two vertices can be two edges apart in the polyhedron and 17 edges apart in their common facet. The paper only needs some walk in that facet. We checked that distinction on [explicit polyhedra](Shortcut.md), rebuilt the theorem in Lean and obtained a distance bound that depends only on the number of facets in excess of the dimension.

## Three ways the reduction could have failed

The [abstract and theorem][statement] concern the [graph of bounded edges][graph], including for unbounded polyhedra. The key [geometric lemma][paper] turns graph distances into a sequence of families of sets of facets. Three distinctions matter on genuine inputs.

| Test | What can go wrong | Why the proof survives |
|---|---|---|
| Stay inside the common facet | In dimension three the distance penalty can be [as large as $n-5$](Shortcut.md) for $n\ge5$ facets. | [Each step changes distance from a fixed root by at most one][intermediate]. Even a long detour visits every intermediate distance. |
| Count independent rows | At opposite vertices of [one 17-dimensional example](Active.md), 17 common facet normals are independent in the ambient space. The vertices are seven edges apart. | On the [space of directions in the affine hull][along] the rank is only ten. The label of size 17 that would falsely identify the two vertices is excluded. |
| Count the unused facets instead | [Complementing tight bases](Complement.md) can leave a label only at distances zero and three, with nothing in between. | The actual [labels][label] are independent sets of tight rows. The connectedness proof concerns those sets. |

In particular the [pivot cycle in finding 74](../README.md) poses no obstacle to the [walk construction][walk]. It improves a linear objective at each move between distinct vertices. It only needs one such walk.

## A second route from the geometry to the theorem

Write $F(r,s)$ for the maximum length of a [layer system][systems] with sets of size at most $r$ and at most $s$ available symbols. In [Lemma 9.2][lemma] the source uses $F(d,n)$ for dimension $d$ and at most $n$ facets. We get the same bound and, for every $d,k\ge0$, the additional inequality

$$
\Delta(d,d+k)< F(k,2k).
$$

For instance, at most three extra facets give the same finite upper bound $F(3,6)$ in every dimension. The proof works directly on the original polyhedron and allows repeated or dependent tight constraints.

1. **Choose bases at the two vertices.** The [finite presentation][presentation] uses at most $n$ rows in the affine hull. Every maximal independent set of rows tight at a vertex leaves zero directions. [Basis.lean](Basis.lean) proves that each then has size exactly $d$. Pick one at each end. Their intersection $T$ has at least $2d-n$ elements.
2. **Keep the entire distance interval.** Use the source layers from the first vertex through the distance of the second. [Links.lean](Links.lean) uses the walk preserving $T$ to put $T$ in every layer. In each layer replace the family by its link at $T$. This keeps all sets disjoint from $T$ that extend $T$ to a member of the old family. This is a [minor][minor] of the same length, so maximal labels still cannot repeat.
3. **Charge both counts.** If $t$ is the size of $T$, the rank is at most $d-t$ and the remaining support has size at most $n-t$. For $n=d+k$ these are at most $k$ and $2k$ respectively. The original distance plus one is the number of layers, so the strict bound follows by [renaming the support][rename]. Using the original budgets $d,n$ in the same argument recovers Lemma 9.2.

[Excess.lean](Excess.lean) derives $\Delta(d,d)=0$ and applies the [original recursion estimates][estimates]. For every $\varepsilon>0$, once $k$ is sufficiently large, **simultaneously for all dimensions**,

$$
\Delta(d,d+k)\le (2k)^{(10\sqrt6+\varepsilon)\sqrt{\log_2 k}}.
$$

The threshold depends on $\varepsilon$ alone. This is a check of the uniform quantifiers in the source. We make no priority claim for this reduction.

## A bound even when the path must stay on the face

[Faces.lean](Faces.lean) works in the induced graph on vertices satisfying a prescribed set $A$ of equalities from the presentation. To connect two such vertices carrying a label $S$, ask the walk lemma to preserve $A\cup S$. The lemma allows dependent rows. The induced walk retains $S$ and the same labeling argument applies using the distances **in that graph**.

[Rank.lean](Rank.lean) proves an additional estimate. Let $c$ be the number of rows in $A$ and let $r$ be their rank on the affine hull. The induced graph has diameter strictly below $F(d-r,n-c)$. Select a maximal independent subset $T$ of $A$ at one vertex. Every direction preserving $T$ preserves all of $A$, or else we could extend $T$. Linking at $T$ therefore removes $r$ dimensions and **all $c$ symbols**. A discarded row in $A$ could never be added to $T$ independently. The proof also handles an empty induced graph through the supremum definition of diameter.

## What was replayed

[The original build](Original.log) uses the final three geometric declarations of [the source proof][lemma]. [The second build](Revised.log) removes all three and supplies the argument above. It recovers both diameter bounds and the abstract's path statement using the same graph and dimension definitions. [The trace](Trace.lean) follows proof values within the project namespace and rejects a revised environment still containing any of the three declarations. The two proofs share the construction of the walks, the layer system and the recursive estimates. This check does not independently prove those ingredients. The three printed theorem statements and the underlying graph, dimension, facet and supremum definitions agree exactly. The 37 original and 53 revised axiom checks report only propositional extensionality, classical choice and quotient soundness.

With the pinned revision in a Git checkout, use Lean 4.34.1, an absolute `LEAN_PATH` for the pinned Mathlib environment and Python 3.10 or later. From this folder run

~~~sh
sh replay.sh /path/to/crypto-notes
~~~

[The collector](collect.py) groups all 33 source bodies reachable from the main module in import order. The builds share 30 bodies. [The replay](replay.sh) uses a fresh directory and compares both Lean transcripts and three exact Python logs. The general geometric examples in the supplements have written proofs with finite checks. The Lean replay verifies the abstract bounds on the upstream definitions. It changes module boundaries and does not constitute a build of the entire repository.

[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/intro.tex#L1-L20
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/Polyhedra.lean#L19-L44
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/diameter.tex#L29-L47
[intermediate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/DistanceLayers.lean#L26-L39
[along]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Inequalities.lean#L55-L90
[label]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra.lean#L20-L56
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Simplex.lean#L95-L125
[systems]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/LayerSystems.lean#L19-L55
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra.lean#L62-L79
[presentation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Facets.lean#L66-L107
[minor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Minors.lean#L123-L133
[rename]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/LargestLength.lean#L65-L99
[estimates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Recursion.lean#L82-L126
