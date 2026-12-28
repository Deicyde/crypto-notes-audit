# Note 180 · How much of each multitwist is enough to recover the graph?

**The two reductions use genuinely different surfaces and twists. Both pass the graph recovery test in Theorem 1.1(a).** For the matrix construction in Lean we prove an exact test on the original integral form. Keep the smallest squared length in each parity class of vectors, together with addition of the classes. The graphs are isomorphic exactly when an additive bijection matches these minima. The test works even for unequal input orders, empty inputs and padded matrices.

For the reduction in the paper the analogous test works from three vertices on. **At two vertices it loses the only bit.** The paper still distinguishes the two graphs using the twist itself. There is no requirement in [Theorem 1.1(a)][paper] or its [formal statement][statement] that first homology suffice, or that two proofs produce the same output surface. We found no violation of either theorem. The [earlier review](../surface180/README.md) checks the input language separately.

## Which construction enters the theorem?

The [opening illustration][picture] for a connected graph gives each edge one tube with one twist. The [Lean example][example] assumes surfaces already cut into tori. Neither is the actual reduction on pairs of arbitrary graphs.

| | Final argument in the paper | Exported Lean construction |
|---|---|---|
| Input | Equal order $n\ge 2$ after preliminary cases | Any two graph codes $G,H$ |
| Pieces | One torus per vertex | A central sphere and a sphere for each row and column |
| Encoding | A tube for every pair of distinct vertices. Twist twice for an edge and once otherwise. | One tube per matrix entry. Twist counts 8 for marked diagonal entries, 7 for edges and 6 otherwise. Row and column necks have counts 1 and 2. |
| Genus | $1+\binom n2$ | $m^2$ with $m=\lvert G\rvert+\lvert H\rvert+2$ |
| Punctures before filling | One per torus | One in total |

The [punctured argument][punctured] uses the complete graph of tubes so the output surface is independent of the edge set. The [closed argument][closed] omits the punctures. Joining the tori along a spanning tree gives genus $n$ and each remaining tube adds one. The [project discloses its different construction][disclosure]. In [the reduction][reduction], a parameter $r$ gives side $r+2$. The [export][main] sets $r$ to the **sum** of the two orders. The [boundary word][boundary] contains both orientations of each of $2m^2$ generators exactly once. Therefore [the marking][mark] has one vertex and size $12m^2-6$. The [genus formula][genus] gives $m^2$, and the [surface constructor][classes] retains or fills the one puncture. The same triangulation is used on both sides of the instance.

## The forms being compared

First fill all punctures and use integral homology on the resulting closed oriented surface. A conjugator extends over the filled points, even if it permutes them. Equivalently, in cohomology we keep only characters annihilating every puncture loop. This matters for the paper's many-puncture case, where the puncture can otherwise carry part of a vertex's flow.

For oriented disjoint core curves, let $d_e(x)$ be the signed intersection of $x$ with core $e$. A twist adds the core class times the signed intersection, up to a common sign convention. Because the cores are disjoint, all cross terms vanish in the product. Pairing $(f_*-I)x$ with $y$ therefore gives, up to that global sign,

$$
B(x,y)=\sum_e w_e d_e(x)d_e(y).
$$

An orientation-preserving conjugator transports this form. Positive weights make its radical exactly the kernel of all the measurements taken together. We quotient by that kernel. Here the quotient is identified with the image of the crossing map. Replacing the image of $f_*-I$ by all integral points in its real span could change its index when a twist is repeated.

In the paper the image of the measurement map is the entire integral flow lattice of $K_n$. Signed crossings balance at every vertex by cutting along the annuli. In reverse, decompose a flow into directed cycles, reversing negatively used edges and taking multiplicities. Each cycle lifts to a closed path by joining consecutive crossings inside the connected vertex pieces. This proves integral surjectivity. Thus the quotient has rank $\binom n2-n+1$ and squared length $\sum_e w_e a_e^2$.

In the matrix construction the tube coordinates are arbitrary integers $a_{ij}$. The neck flows are determined by conservation on each sphere. The [source form][form] and [twists][matrix] give exactly

$$
Q_D(a)=\sum_{ij}D_{ij}a_{ij}^2+
\sum_i\left(\sum_j a_{ij}\right)^2+
2\sum_j\left(\sum_i a_{ij}\right)^2.
$$

The sign on the column sum vanishes on squaring. Only the first hole of each tube carries a positive twist count. The [word encoding][word] accounts for handedness separately. In the formal proof, [the rim calculation][isometry] uses integer characters of the loop group. It supplies a function preserving every bilinear pairing. Its type alone does not assert bijectivity. For these matrices, however, the images of the standard units have squared lengths 9 to 11. The [source argument][short] proves they are signed units and preserve the row and column relations, hence form a basis. Agreement of pairings against this basis determines the image of every vector by positive definiteness. This justifies an integral equivalence here without imposing that property on an arbitrary function.

The forms from the two families are **never integrally isometric**. At $n=2$ the paper's quotient has rank zero. For $n\ge3$ a triangle flow has squared length at most six. On the matrix side a single unit costs at least $6+1+2=9$, and if the sum of entry squares is at least two their contribution alone is at least twelve. [Form.lean](Form.lean) checks the lower bound on the original matrix form.

## Recovering the measurements from the minima

For a positive integral lattice $L$ let $F(x)$ be the minimum squared length of a lift of $x\in L/2L$. Retain this function on its additive group. For any integral equivalence the induced map on that group preserves $F$. We ask whether preserving just $F$ by a group isomorphism suffices to recover the graph.

Each measurement has a sign $u_i(x)$ equal to $+1$ on even values and $-1$ on odd ones. Its square costs at least one on an odd value and at least zero otherwise. If these bounds can be attained simultaneously, then

$$
2F(x)=\sum_i w_i(1-u_i(x)).
$$

For any nonconstant sign character $v$, multiply by $v(x)$ and sum over $x$. A nonconstant sign character sums to zero by translating by a point where it is negative. The product of two distinct ones is also nonconstant. Consequently

$$
\sum_x 2F(x)v(x)=-\lvert L/2L\rvert\sum_{i:u_i=v} w_i .
$$

This recovers each **distinct nonconstant** character with its total weight. Repeated measurements cannot be distinguished by this calculation. [Walsh.lean](Walsh.lean) proves the identity and matching of weighted families. [Minimum.lean](Minimum.lean) proves the least-value calculation and connects it to the matching.

### The paper's graph of tori

Reduction modulo two identifies the flow lattice modulo twice itself with all even-degree edge subsets. Indeed two flows of the same parity differ by twice an integral flow. Every even subset lifts with values $0,\pm1$ by orienting Euler circuits in its components. This proves simultaneous attainment. The more general [balanced orientation lemma](Balance.lean) also gives zero imbalance at every even-degree vertex.

* At $n\ge4$ every edge occurs in a triangle, and of the triangles through a given edge at least one avoids any other specified edge. The edge characters are therefore nonconstant and distinct. Their recovered weights mark the graph. A matching of characters preserves the supports of all binary cycles, in particular the three-edge supports, precisely the triangles. Two different edges meet just when they occur together in a triangle. For a triangle $a=uv,b=uw,c=vw$, the star of $u$ consists exactly of the edges meeting both $a$ and $b$ except $c$, counting each edge as meeting itself. Thus all vertex stars are recovered, forcing a vertex permutation. Merely preserving edge adjacency would miss this distinction at $n=4$.
* At $n=3$ all three edge characters coincide. The nonzero parity minimum is $3+\lvert E(G)\rvert$, which still determines a simple graph on three vertices up to isomorphism.
* At $n=2$ both graphs give the zero flow lattice. The separating core remains essential. One and two twists have different exponents on the unique reduction curve and are not conjugate. The paper invokes the reduction curves with their twist data, so it covers this case too.

In the other direction a graph isomorphism gives a signed permutation of flow coordinates preserving all lengths. [Stars.lean](Stars.lean) proves the triangle and vertex arguments, including the matching of weights given the description of the three-edge supports. The passage from the surface to flows, the identification of the cycle space and the application of those lemmas here are written arguments. Recovery from the full weighted lattice for $n\ge4$ also fits the metric graph Torelli theorem of [Caporaso and Viviani, Theorems 4.1.9–4.1.10](https://arxiv.org/pdf/0901.1389#page=17).

### The matrix construction

Here the binary group consists of **all** $m\times m$ bit matrices. Think of the odd entries as edges of a bipartite graph. Orient the edges with imbalance at most one at every vertex. For example, link all odd-degree vertices to an extra vertex, orient Euler circuits and delete the extra edges. Give an entry value $+1$ for row-to-column and $-1$ in reverse, with zero off the support. Every entry and every neck simultaneously meets its parity lower bound.

For $m\ge2$ the single-entry, row and column characters are distinct and nonconstant, as seen by testing matrices with one odd entry. Their weights distinguish the three types. A class with just one odd entry activates exactly its own row and column. A character matching must therefore permute the entries by independent row and column permutations. In the [graph encoding][graph] the eights identify the real vertices and force the two permutations to agree on them. The sevens recover the edges. This uses the original simple graph relation, including its treatment of diagonal bits and nonsymmetric raw input.

**The full matrix equivalence is checked in Lean.** [Grid.lean](Grid.lean) and [Recover.lean](Recover.lean) recover the two permutations and the original graph relation. [Lift.lean](Lift.lean) derives the simultaneous small representative from the orientation lemma. [Cosets.lean](Cosets.lean) instantiates the characters on matrices over $\mathbb Z/2$ and proves existence of minima. [Test.lean](Test.lean) proves both directions for every common side at least two containing both graphs, then specializes to the exact side used in the exported reduction. The statement of `exported_size` has no assumption about a lift, a character matching, a conjugator or an isometry.

This is a test of what information the reduction preserves. Listing all parity classes is exponential in the lattice rank. The test gives no polynomial-time algorithm for comparing arbitrary surfaces or lattices.

## Why the addition table matters

It is insufficient to keep just the **unordered list** of the paper's parity minima. There are examples at every order from seven on. On vertices 0 through 6 take the common edges 01, 02, 04, 13, 14, 23, 25. Give $G$ the additional edge 46 and $H$ the additional edge 36. The unique vertex of degree two lies on a triangle in $H$ and on none in $G$. Yet all 32,768 minima agree as multisets.

To see this, for a vertex subset $A$ let $\delta A$ be the cut it defines in the complete graph. The generating polynomial is

$$
\sum_x t^{F(x)}
=2^{-n}\sum_{A\subseteq V}\prod_{e\in E(K_n)}
\left(1+(-1)^{[e\in\delta A]}t^{w_e}\right).
$$

On expansion, every even-degree support has sign $+1$ for every subset. For any support with an odd-degree vertex, toggling that vertex in $A$ pairs opposite signs. This proves the formula. Since the number of weight-two edges is fixed, the product depends only on the side size and the number of weight-two edges crossing. The complete cut has size $|A|(n-|A|)$.

[Seven.lean](Seven.lean) checks an explicit involution on the 128 masks matching both counts and verifies the difference in the degree-two triangle test. When isolated vertices are added to both input graphs, keep their membership bits unchanged in this involution. The two counts still match and the degree-two distinction persists. Thus the collision holds at every larger order. [unordered.py](unordered.py) verifies the seven-vertex histogram both by expansion and by directly enumerating the binary cycle space. The corresponding integral Gram determinants are **1,139,260** and **1,139,084**. The unordered minima therefore do not even determine the determinant.

## Finite controls

[check.py](check.py) covers 1,100 labelled graphs of orders zero through five, including 1,052,742 ordered comparisons at equal order. Orders zero and one are boundary controls. It checks 66,068 minimum values and their integer transform, enumerates the linear maps preserving the edge characters and compares graph classes with the padded matrix orbits at common side five. At order four, exactly 24 of 48 edge-adjacency symmetries preserve triangles. At order five, the star at vertex 0 together with edges 12 and 13 has determinant 1728, as does the complete graph on 0 through 3 with isolated vertex 4. Their degree lists differ. The determinant alone loses information.

[matrix.py](matrix.py) checks all 66,064 binary supports at sides two through four, for a path and a padded path at each size. It checks the entire transform before and after a binary change of basis. A separate enumeration of all ternary lifts checks the unpadded samples at sides two and three. These small sides test the general matrix lemma, independently of the larger side the exported function may choose.

## Replay and limits

With absolute paths to the pinned source and audit repositories, Lean 4.34.1 and Python 3.10 or later, run

~~~sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake env sh "$AUDIT/audit-dec27/homology180/replay.sh" "$SOURCE" > fresh.log
diff -u "$AUDIT/audit-dec27/homology180/verified.log" fresh.log
~~~

[bundle.py](bundle.py) takes the graph definitions, measurements, graph relabeling and short-vector lemmas verbatim from the pinned Git objects, using smaller imports and section wrappers. It appends [Form.lean](Form.lean) to the same module to use private lemmas. We use the source graph relabeling results and its classification of short vectors for the length bound. The parity proof of graph recovery does not import the source's isometry-to-permutations proof. We did not rebuild the topological construction or the running-time proof. The [runner](replay.sh) compiles eleven modules in a fresh directory, treats warnings as errors, checks [73 axiom reports](expected.log), then verifies the [flow](check.log), [matrix](matrix.log) and [unordered](unordered.log) outputs. The [fresh replay](verified.log) contains all four logs.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/tex/intro.tex#L11-L17
[picture]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/tex/pieces.tex#L3
[closed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/tex/closed.tex#L235-L236
[punctured]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/tex/punctured.tex#L114-L116
[disclosure]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/lean/README.md#L57-L60
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/lean/MappingClasses/Statements.lean#L19-L35
[example]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/lean/MappingClasses/Examples/Tubes.lean#L84-L92
[reduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/lean/MappingClasses/Hardness/Reduction.lean#L68-L91
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/lean/MappingClasses/Hardness/Main.lean#L85-L102
[boundary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/lean/MappingClasses/Hardness/Reduction.lean#L27-L45
[mark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/lean/MappingClasses/Groups/Marking.lean#L29-L42
[genus]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/lean/MappingClasses/Definitions.lean#L77-L78
[classes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/lean/MappingClasses/Hardness/Classes.lean#L20-L23
[form]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/lean/MappingClasses/Hardness/Homology.lean#L55-L65
[matrix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/lean/MappingClasses/Hardness/Matrix.lean#L23-L35
[word]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/lean/MappingClasses/Hardness/Main.lean#L40-L62
[isometry]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/lean/MappingClasses/Hardness/Homology.lean#L104-L147
[short]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/lean/MappingClasses/Hardness/Matrix.lean#L55-L101
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000180-mapping-class-conjugacy-gi-equivalent/lean/MappingClasses/Hardness/Graphs.lean#L16-L75
