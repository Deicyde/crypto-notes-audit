# Note 189 — five branching edges are necessary and sufficient

Call an edge of a finite abstract simplicial complex **branching** if it belongs to at least three distinct triangles. Work in dimension at most two, with no additional identifications of simplices. Contractibility means a homotopy of the identity to a constant in the geometric realization.

**Sharp threshold.** With at most four branching edges, a nonempty complex is contractible exactly when its reduced integral homology vanishes. With exactly five branching edges, deciding contractibility is undecidable, even with all the following promises.

* The complex is finite, pure of dimension two and integrally acyclic.
* The five branching edges form the fixed graph $K_4$ minus an edge.
* Every other edge belongs to exactly two triangles.

This is a written extension of [Corollary 1.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/tex/intro.tex#L25-L29). The [upstream Lean theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Main.lean#L49-L65) covers the acyclic pure case without the branching bound. All links are pinned to `a9d52cd52f439085d5bcb306a8c318cd258878e9`.

## Why four cannot suffice

Acyclicity is decidable by integer boundary matrices. It includes connectedness for nonempty complexes. Suppose $K$ passes this test. Repeatedly collapse a triangle across an edge that occurs in just that triangle, removing the triangle and the edge. Each collapse preserves the homotopy type and cannot increase the number of branching edges. Call the remaining complex $X$.

Let $S$ be the graph of all vertices of $X$ and all edges of triangle degree **other than two**. Its edges have degree zero or at least three. A degree-zero edge must be a bridge of the full one-skeleton. Otherwise a graph cycle through it gives a mod-two homology class that cannot be a boundary, since no triangle uses that edge. Here integral acyclicity implies mod-two acyclicity, for example by the universal coefficient theorem.

Thus the cycle rank $r$ of $S$ is the cycle rank of its branching edges alone. A simple graph with at most four edges has cycle rank at most one. Two separate cyclic components need at least six edges, and a connected component of rank at least two on $j$ vertices needs at least $j+1$ edges, which requires $j\ge4$ by simplicity.

**Reduction to a presentation with $r$ generators.** The following argument works for every $r$. Extend a spanning forest of $S$ to a spanning tree $T$ of the one-skeleton of $X$. The usual edge presentation of the fundamental group sets tree edges to the identity, uses one generator for each remaining edge, and reads the oriented boundary of each triangle as a relator. There are exactly $r$ non-tree edges of $S$. Each remaining generator occurs on precisely two distinct triangles.

Form the graph $D$ with one vertex for each triangle, joining two triangles across each of these remaining non-tree edges of degree two. This graph is a forest. Otherwise mark the primal edges belonging to a cycle in $D$ by one and all other edges by zero. Each triangle has zero or two marked sides. This is a nonzero mod-two cocycle vanishing on $T$. Since $H^1(X;\mathbb F_2)=0$ it is a coboundary, but a vertex function with coboundary zero on a spanning tree is constant.

Root each component of $D$. Starting at a leaf, its edge to the parent occurs exactly once, with sign $\pm1$, in that leaf's relation. Solve for it, substitute in the parent relation and erase this generator and relation. The solved word involves only non-tree edges of $S$, since all child edges have already been eliminated. In particular a later parent edge still occurs exactly once in the relation used to eliminate it. After processing the forest only the $r$ generators from $S$ remain. In fact the presentation is balanced, since $\chi(X)=1$ gave equally many generators and triangle relations at the start.

For $r\le1$ the group is cyclic and equals its abelianization, which is zero by $H_1(X;\mathbb Z)=0$. Hence $X$ is simply connected. An acyclic simply connected finite two-complex is contractible, as [proved upstream](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Topology/Contractible.lean#L33-L55). If no triangles remain, the connected acyclic graph is a tree. The converse follows from homotopy invariance. Rejecting the empty complex separately completes the algorithm.

There is a separate threshold for a different operation. When the graph of branching edges is a forest, $r=0$ after the free collapses. For an acyclic input with $F$ remaining triangles, $D$ then has $F$ vertices and $F$ edges, impossible for a forest unless $F=0$. The remaining tree collapses to a point. Thus acyclic inputs with at most two branching edges are simplicially collapsible. Three can already prevent that. Attach a single disc with boundary word $ppp^{-1}$ on a three-edge cycle by the collar below. Every old edge has degree three and every new edge degree two, so no elementary collapse is possible. Its fundamental group is trivial, and its Euler characteristic is one, giving contractibility by the same argument as below.

## Five edges suffice

Fix one finite presentation $Q$ on $k$ generators with an undecidable word problem. The [word-to-presentation algorithm](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/tex/intro.tex#L17-L23) produces two relators on $p,t$ presenting a perfect group $P_w$ which is trivial exactly when $w=1$ in $Q$. For the trivial case, perfectness is automatic. The [actual algorithm](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Algorithms.lean#L76-L106) uses the same $n=36(k+3)+2$ for all $w$ by [the exponent definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Encoding/Words.lean#L19-L28). Its first relator is

$$
p^{-2}t^n p^2t^{-(n+1)} .
$$

It uses $p$ four times and $t$ exactly $2n+1$ times. The second relator is nonempty even after free reduction. Its exponent sum in $p$ is one, since all layers and the middle of $W$ are products of conjugates of commutators. See [the word construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/tex/encoding.tex#L62-L70) and [the balanced relations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/tex/balanced.tex#L4-L17). One may take $k=2$ by the [fixed two-relator example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Main.lean#L26-L29), giving $n=182$.

Replace the paper's [two triangular circles at a common vertex](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Topology/PresentationComplex/Rose.lean#L19-L23) by the two unfilled loops

$$
p=(0,1,2,0),\qquad t=(0,1,3,0).
$$

These use exactly five edges. The edges $01,12,13$ form a spanning tree, so the loops freely generate the fundamental group. Read negative letters backwards and concatenate at vertex 0. A nonempty relator gives a cyclic boundary walk $x_0,\ldots,x_{m-1},x_m=x_0$ with $m\ge3$ and consecutive vertices distinct. An immediate reversal is harmless.

For each walk use a fresh central vertex $z$ and fresh vertices $y_0,\ldots,y_{m-1}$. Add the following triangles and their faces for each $i$ modulo $m$, following the [upstream collar construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Topology/PresentationComplex/Discs.lean#L18-L31).

$$
\{y_i,x_i,x_{i+1}\},\quad
\{y_i,y_{i+1},x_{i+1}\},\quad
\{z,y_i,y_{i+1}\}.
$$

**No accidental identifications.** The three triangle types differ by their number of old vertices. Within a type the fresh ring vertex or the consecutive ring pair identifies the sector, since $m\ge3$. Different discs have disjoint fresh vertices. Each ring edge is in the second and third triangles of its sector. Each spoke from the center is in two consecutive cone triangles. The two edges from $y_i$ to old vertices are distinct, one to $x_i$ and the other to $x_{i+1}$. Each belongs to the first triangle of sector $i$ and to precisely one neighboring collar triangle of the second type. Thus each new edge has degree two. Repeated boundary traversals identify only the intended old vertices and old edges. In particular every old edge has one distinct incident triangle per traversal. The first relator alone puts all five old edges above degree two.

Equivalently this is a triangulated disc with its outer boundary glued along the prescribed walk. No interior faces are folded, by the preceding check. Each disc adds $m+1$ vertices, $4m$ edges and $3m$ triangles. Starting from four vertices and five edges, two discs therefore give $\chi=1$. The result is connected and pure. By van Kampen its fundamental group is $P_w$, so $H_1=0$ by perfectness. Its integral $H_2$ is free as a subgroup of the triangle chains, of rank zero by Euler characteristic. Thus it is acyclic and contractible exactly when $w=1$ in $Q$.

The construction computes an explicit face list for every input, so even a partial algorithm required to halt and answer correctly only on the stated promise would decide the fixed word problem. All edges have degree at least two, so there is no elementary simplicial collapse even on the contractible instances. The [overview’s description of shrinking](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/README.md#L9-L12) refers to continuous contraction.

## Reproduce the finite checks

Run `python3 -B branching.py --full` in this directory with Python 3.10 or later. The [script](branching.py) uses the standard library. The full run needs several hundred megabytes of memory. Omit the flag for just the small checks. Its [recorded output](branching.log) separates three checks.

1. It enumerates all 7,056 ordered pairs of nonempty words of lengths one through three on the four signed letters. This includes immediate reversals and repeated edges. Each unordered triple is checked for distinct vertices and for duplication before insertion. Edge counts are compared with actual boundary traversals.
2. On three small complexes, it reconstructs the tree presentation from unordered triangles. It checks the dual forest, eliminates generators, recovers the starting relators up to cyclic reduction, rotation and inversion, and checks determinant of absolute value one. The five-edge examples include both the trivial group obtained with second relator $p$ and a separate nontrivial example $p^2=t^3=(pt^{-1})^5$. The permutations $(1\,2)(3\,4)$ and $(1\,3\,5)$ certify the latter. These small examples illustrate the geometry. Neither is claimed to be an output of the 305-layer algorithm.
3. The full test runs the construction on two elementary inputs. It follows the [product relators](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Encoding/Product.lean#L20-L29), [ordered relations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Encoding/Relations.lean#L38-L49), [powers and conjugators](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Encoding/Words.lean#L19-L54), [nested layers](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/LongWord.lean#L114-L125), and [final substitution](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Definitions/Presentations.lean#L19-L25). Each has 305 layers. For the first input the empty word gives identity in the middle. For the second the word $x$ is nontrivial since it maps to the generator of $C_2$ with $y$ mapping to the identity. This exercises the full middle word. The contractibility labels follow from the proof.

| Input $Q$ and $w$ | Contractible | Reduced relator lengths | Distinct unordered triangles | Degree-two edges | Branching edges |
|---|---|---|---:|---:|---:|
| $\langle x,y\mid x,y\rangle$, empty | Yes | 369 and 2,190,829 | 19,720,782 | 26,294,376 | 5 |
| $\langle x,y\mid x^2,y^2\rangle$, $x$ | No | 369 and 16,464,253 | 148,181,598 | 197,575,464 | 5 |

In each large test, every sorted triple is assigned a slot by disc, number of old vertices and ring vertex or consecutive ring pair. Equal triples necessarily occupy the same slot. The script verifies every slot is occupied exactly once, checks the old edge degrees against the letter counts, and counts incidences of all ring edges, spokes and edges between old and fresh vertices. This avoids storing millions of Python sets. These are independent finite checks of the construction. The universal conclusions rely on the written proof and the cited upstream results.
