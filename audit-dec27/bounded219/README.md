# Note 219 · Simultaneous choices of bases on bounded polytopes

**Suppose each vertex keeps a nonempty selection of facet bases and all their subsets, and the distance layers must still satisfy Lemma 9.2. In dimension six, a bounded polytope of diameter five can force one vertex to keep arbitrarily many bases.** With $16k+8$ facets the examples below require exactly $k$ as the maximum number kept at any vertex. The lower bound uses just one starting vertex. The matching choice works for every starting vertex at once.

The [earlier check](../paths219/README.md) found that on a bounded polytope one can leave just one arbitrary basis at **any one** vertex while keeping all bases elsewhere. The distinction is whether the choices have to work together. In dimension three we prove one basis at **every** vertex suffices for a fixed start. We leave dimensions four and five open here.

[Theorem 1.1][paper] and [its formal statement][theorem] pass this check. Both [the paper's proof][reduction] and [the Lean construction][label] keep every independent set of tight facets. The counterexample concerns a proposed simplification of that step. It changes neither the diameter bound nor the earlier [pivot-rule finding](../../proof-scope/Geometry.md).

## What the proof needs

A basis at a vertex is a set of $d$ incident facets whose normals are independent in the affine hull. At every vertex select a nonempty collection of bases and give it as labels all subsets of those bases. Starting at a vertex $R$, collect labels at each graph distance. The [layer condition][layers] requires a label occurring at two distances to occur at every intervening distance. Maximal labels cannot repeat in different layers because the $d$ independent equalities determine the vertex.

Lean uses a [stronger sufficient condition][routes]. The vertices carrying any one label should be connected by walks that only visit carriers of that label. This implies the distance condition for every start. A lower bound for a single start therefore applies to this stronger condition too. Below we attain it with connected carriers.

## One construction, two size regimes

Use as a fibre $P$ a product of one or more convex polygons with a multiple of four sides each, optionally times segments. Put the origin in the interior. Write $p,f,M$ for its dimension, number of facets and number of vertices. It is simple, with $p$ incident facets at each vertex. Write $I(x)$ for those facets at $x$.

| Fibre $P$ | Dimension $d$ | Facets | Optimal maximum bases per vertex |
|---|---:|---:|---:|
| A $4k$-gon | $6$ | $16k+8$ | $k$ |
| A $p$-cube, $p≥2$ | $2p+2$ | $4d$ | $2^{p-2}$ |
| Product of $r$ polygons with $m$ sides each, $4\mid m$ | $4r+2$ | $4rm+8$ | $m^r/4$ |

A cube here is a square times segments. In every row the graph diameter is five.

### Geometry and distances

Take a heptagon in the unit square with the three additional inequalities
$$
u+v\ge 3/8,\qquad 2u+v\ge1/2,\qquad u+2v\ge1/2.
$$
Over $(u,v)$ put the two independently scaled copies of $P$
$$
X\in(1+u-v)P,\qquad Y\in(1-u+v)P.
$$
For instance, an inequality $a\cdot x\le1$ of $P$ gives $a\cdot X\le1+u-v$. A zero scale forces the zero vector by boundedness. This is a bounded, full-dimensional polytope of dimension $d=2p+2$. Each base edge contains a relative interior point with both scales positive. Each fibre inequality can be tight alone over an interior base point. Thus the seven base rows and $2f$ fibre rows are exactly the facets, using the [source's geometric convention][poly].

Add the point $R$ with $u=v=7/40$ and $X=Y=0$, taking the convex hull. It violates just $u+v\ge3/8$, strictly satisfying all other inequalities. The visible facet is replaced by cones from $R$ over its ridges. Indeed, the new hull is the union of the old polytope and the pyramid over that facet, meeting precisely along the facet. Each side of the pyramid lies in a supporting plane obtained by a positive combination of the violated row and the adjacent row that vanishes at $R$. The two end ridges and $2f$ fibre ridges give $2f+2$ new facets. The total is $4f+8$.

The following lists all vertices besides $R$. A pair $(x,y)$ denotes the scaled copies of those fibre vertices. At zero scale the corresponding index disappears.

| Base points | Vertices above each point | Distance from $R$ |
|---|---:|---:|
| $(1/8,1/4)$ and $(1/4,1/8)$, the two ends of the visible facet | $M^2$ | 1 |
| $(0,1/2)$ and $(1/2,0)$, the two low points | $M^2$ | 2 |
| $A=(0,1)$ and $B=(1,0)$ | $M$ each, denoted $A_y$ and $B_x$ | 3 |
| $H=(1,1)$ | $M^2$, denoted $H_{xy}$ | 4 |

To verify the list before adding $R$, hold the normalized coordinates fixed. This gives an affine section over the heptagon. Extremality requires a base vertex, and within its fibre exactly the product vertices work. An edge over one point is an edge of that product. An edge projecting to a segment must project to a base edge. Otherwise, at its midpoint we can lift a transverse base segment by the same affine section, contradicting the face property. In the interior of a base edge both scales are positive. The two normalized points there must be extreme, since a nontrivial segment within the fibre would again be transverse. Conversely, fixing both normalized vertices along a base edge by their incident facets gives a segment face. Thus a projected step preserves every index that stays live.

Adding $R$ preserves all old edges, including the edges in the boundary of the visible facet. It introduces precisely the edges from $R$ to that facet's vertices. The distances follow by walking around the heptagon from its two exposed ends. No edge skips one of the displayed levels.

The diameter is five. Two vertices at levels at most two are within four steps via $R$. A low vertex on the $A$ side reaches any $H_{ij}$ in at most four steps through $A_y,H_{iy},B_i$. Interchange the two sides for the other low point. A level-one vertex needs at most one preliminary step. A low vertex reaches any middle vertex within five via $R$. Two high vertices can reset their indices one at a time in four steps, and a middle vertex reaches any high vertex in at most three. Two middle vertices on opposite sides share a high neighbour, and on the same side they are within four through the other side. For equality, start at a level-one vertex and choose a high target at fibre distance at least two in **each** index from the initial pair. A route through $R$ costs at least five. A route of four steps or fewer has only three upward steps and at most one step within a level. It passes only one collapsed fibre. The surviving index can move by at most one edge.

## The lower bound already holds for one root

Both low vertices for $(x,y)$ and the high vertex $H_{xy}$ are simple. Their unique bases all contain the tag $I(x)\sqcup I(y)$, with distinct row names for the two fibres. The tag must therefore occur at level three. Its only possible carriers there are $A_y$ and $B_x$, since the live index is uniquely determined.

At $A_y$ all the collapsed rows involve just the $p$ coordinates of $X$ and $u-v$. An independent basis can keep at most $p+1$ of them. Two different $p$-element incident sets within these rows share at least $p-1$ facets, so their vertices are adjacent. Indeed those common equalities cut out an edge of the simple fibre. The graph of a product of even polygons and segments is bipartite. Hence no three different vertices fit. The same argument holds at $B_x$.

There are $M^2$ tags and just $2M$ possible carriers at level three. With a maximum of $b$ bases per carrier their capacity is at most $4Mb$. This forces **$b\ge M/4$**. The argument permits arbitrary choices at every other vertex, including choices that depend on $R$.

### Starting at an endpoint of a diameter

The vertex $R$ has eccentricity four. Would the proof need fewer bases if it started at the end of a shortest path of length five? **Every level-one vertex in the polygon family is such an endpoint. With any of them as the start, some middle vertex has to keep at least $k$ bases.**

Fix one of them. In each polygon discard its starting index and the two neighbours of that index. This leaves $M-3$ choices on each side. For each remaining pair $(x,y)$ the high vertex is at distance five, by the diameter argument. Both corresponding low vertices are at distance three. The route through $R$ gives the upper bound. Two steps cannot suffice since they would have to include a step up, could never reach a collapsed fibre and would leave at most one step to change indices.

The tag for $(x,y)$ must now occur at distance four. All level-one vertices are within two and all low vertices within three. The only high vertex where the tag can be tight is its own $H_{xy}$. Thus the same two choices $A_y,B_x$ must cover the tag. They have at most two such tags per basis. Counting just the remaining square gives
$$
(M-3)^2\le 4(M-3)b,\qquad b\ge\lceil(4k-3)/4\rceil=k.
$$
The [Lean count](Diameter.lean) permits any common reindexing of this square after rotating the two polygon indices independently.

One can even force the obstruction from **both ends of the same diameter** in dimension twelve. Take the Cartesian product of two copies of the six-dimensional example. Use the pair $(S,H),(H,S)$, where $S$ is the chosen level-one vertex and $H$ a high vertex at distance five from it. Product distances add, so the pair is at distance ten, the diameter. A product basis is a union of factor bases since the two blocks of normals have complementary coordinate spaces. For the first start restrict to the slice with second coordinate $H$. Include the full, unique second-factor basis at $H$ in each tag. These extra facets force that coordinate, so every occurrence of the tag lies in this slice, where the distances are exactly the first-factor distances from $S$. The preceding count applies. Exchange factors for the second start. This gives a lower bound of $k$ for either orientation, even with different choices of bases for the two starts. We do not assert optimality in the product or a bound for every pair realizing its diameter.

## Matching bases that work for every start

Divide the first polygon of $P$ into two consecutive halves of its vertex cycle. Use the half containing a vertex's first coordinate as its colour. Within each half pair consecutive vertices, holding every other coordinate fixed. Each colour contains $M/4$ pairs. This colour is separate from the alternating parity used for the lower bound.

* At $A_y$ keep one basis for each pair $(x,x')$ of the same colour as $y$. Use $I(x)\cup I(x')$ in the collapsed fibre, $I(y)$ in the live one and $u=0$.
* At $B_x$ keep one basis for each pair $(y,y')$ of the opposite colour to $x$. Use the corresponding union, $I(x)$ and $v=0$.

These are bases. In the collapsed fibre the $p$ incident equations for $x$ give $X=(1+u-v)x$. The extra row at $x'$ is strict at $x$ before scaling. It forces the scale to zero, fixing $u-v$. The stated base equality then fixes both base coordinates. The remaining equations determine the live point. The verification at $B_x$ exchanges the coordinates. Every tag now occurs in exactly one of these bases.

Use a single basis everywhere else. At $R$ choose any basis. At either end of the old visible facet, keep the $2p$ live rows, the adjacent sloping base row and the new row over its ridge with the visible facet. The last two equations are equivalent to the two original base equations there. Low and high vertices already have unique bases.

### Checking every label

The following checks concern the induced graph of vertices whose selected bases contain a given subset. The graph of each fibre face is connected. Its intersection with either colour class, if nonempty, is also connected. On the first polygon this restricts a vertex, an edge or the whole cycle to a consecutive half, and the other factors are unchanged.

1. **Only fibre rows, compatible on both sides.** Here compatible means that some fibre vertex has all the indicated rows. At each of the five base points with both scales positive, the carriers form a product of faces. The two low points and the two level-one points are linked consecutively, matching the same indices across each base edge. The top is connected separately. At least one middle vertex connects them by the tag assignment. Every other middle carrier also attaches on both sides. In a union $I(x)\cup I(x')$ for a matched pair, a compatible subset is contained in $I(x)$ or $I(x')$. The two exclusive facets are nonincident sides of the first polygon, so they cannot both be required. Thus a matching completion always exists. The empty label also carries $R$, adjacent to level one.
2. **Incompatible fibre rows.** An incompatibility in one fibre requires that fibre to be collapsed. Only one middle side is possible. Among the live vertices satisfying the other rows, the collapsed rows allow either colour, just one, or neither, according to which pair unions contain them. This leaves a connected set or the empty set. Two incompatible fibres have no carrier.
3. **Old base rows.** The rows $u=1$ and $v=1$ occur only at the top in the retained bases. Each sloping row occurs at an end of the visible facet and the adjacent low point. The row $u=0$ occurs at the corresponding low point and $A$, and $v=0$ behaves symmetrically. Within these sets the same face, matching and attachment arguments apply. Two distinct old base rows restrict to at most one base point.
4. **New rows.** Outside $R$ the only new rows retained are those over the two sloping ridges, each on just its own level-one fibre. Any further old rows cut out a product of faces there and exclude $R$. If $R$ also carries the label it is adjacent to the entire fibre.

This proves connectedness wherever a label occurs. The same choices thus attain $M/4$ for both the weakest test at the stated root and the stronger test of [the formal proof][routes].

## Why three dimensions are different

Fix a starting vertex of a bounded three-dimensional polytope. For a polygonal facet and a layer strictly between the minimum and maximum distances on that facet, take the two boundary arcs between a low and a high vertex. Distance changes by at most one along edges. Each arc has an internal vertex in the desired layer. Draw the diagonal joining one such vertex on each arc.

Within one layer these diagonals give a simple planar graph. A diagonal lies inside its own polygon, and there is only one per polygon at this layer. Two distinct facets cannot have the same diagonal, since two vertices they share lie on a common edge. Different layers use disjoint vertex sets. Thus every set of diagonals has at most three times as many edges as distinct endpoints, by the planar edge bound. Hall's theorem assigns each diagonal to an endpoint with no vertex receiving more than three, using three slots per vertex.

At each vertex keep the assigned facets and complete to any three incident facets. They are independent since the rays of the normal cone cut a transverse plane in the vertices of a convex polygon. No three such vertices are collinear. Every singleton label appears at all strictly intermediate levels between its original extrema, so deleting either extremal occurrence cannot make a gap. A pair of facets can occur only at the ends of an edge or at a single vertex. A triple determines its vertex. This proves the layer condition for the chosen start. The assignment may depend on that start.

## What is checked

* [Count.lean](Count.lean) proves the two-pattern capacity, the resulting lower bound and the matching allocation. [Cycle.lean](Cycle.lean) checks the actual cyclic row sets for every $4k$-gon with $k>0$. [Product.lean](Product.lean) verifies the tagged product rule for incidences, parity and pairs.
* [Source.lean](Source.lean) takes [the source's own convexity condition][layers] as input to the count. In the other direction it verifies the source’s labeling conditions for bases with connected carriers, fixed size and unique ownership. [Route.lean](Route.lean) proves the walk lemmas for one or two connected sets of carriers with the stated attachments.
* [Planar.lean](Planar.lean), [Hall.lean](Hall.lean) and [Triple.lean](Triple.lean) derive a source layer system from the three-dimensional incidence, sparsity and distance conditions. [Diameter.lean](Diameter.lean) applies the lower count to the cyclic incidence sets from both the added vertex and a diameter endpoint and checks both [growth estimates][bounds] with the original order of quantifiers. It imports the [actual proofs of Theorem 1.1][main] and reports their axiom dependencies.
* The general geometric construction, its graph, the verification of the walk hypotheses, the Cartesian product argument and the planar drawing argument are written proofs. The Lean files prove the indicated implications and counting results. They do not formalize the convex hull construction over the reals.
* [polygon.py](polygon.py) tests cubes of dimensions two through four as fibres. [cycle.py](cycle.py) uses polygons with 4, 8, 12 and 16 sides. Both use exact integer ranks to check the facets and the adjacency of every vertex pair on the displayed lists, then check the distances, capacities, selected bases and connectivity of **every** retained label. The polygon tests also compute all pairwise distances and check the restricted square of tags at every level-one start. The vertex lists use the geometric description above. See the [box results](boxes.log) and [polygon results](polygon-cases.log).

## Replay

Use a clean checkout of the source at `a9d52cd52f439085d5bcb306a8c318cd258878e9`, Lean 4.34.1, Python 3.10 or newer and absolute paths.

~~~sh
SOURCE=/path/to/crypto-notes
AUDIT=/path/to/crypto-notes-audit
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build PolyhedronDiameter.Main
lake env sh "$AUDIT/audit-dec27/bounded219/replay.sh" "$SOURCE"
~~~

The [runner](replay.sh) checks all nine comparison files separately in a fresh directory, rejects proof placeholders and treats warnings as errors. It compares the [40 axiom reports](expected.log) and the two sets of finite checks. The [complete output](verified.log) records the replay.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/intro.tex#L13-L21
[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Statements.lean#L17-L29
[reduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/diameter.tex#L27-L46
[label]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra.lean#L18-L55
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/LayerSystems.lean#L36-L45
[routes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/DistanceLayers.lean#L18-L38
[poly]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/Polyhedra.lean#L20-L42
[bounds]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Statements.lean#L56-L62
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Main.lean#L15-L24
