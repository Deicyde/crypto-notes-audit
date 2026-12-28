# Note 219 · Can we replace the tight facets by their complements?

**No.** Even on simple polyhedra, a set in the proposed labels can occur at each end of a diameter and be absent at every intermediate distance. The first possible excess $k=n-d$ is **three for unbounded polyhedra and four for polytopes**, in every dimension $d\ge2$. Thus the failure also occurs when $k<d$, where the substitution would save rank. It does not affect [Lemma 9.2][paper].

## The test

Take a pointed $d$-dimensional polyhedron with $n$ distinct facets, working inside its affine hull. A basis at a vertex is a set of $d$ tight facets with independent normals. Every vertex has one by the [maximality argument][basis]. Form the proposed label by taking the complements of all its bases and all subsets of those complements. Thus a set $T$ occurs when some tight basis avoids $T$. At a simple vertex this says the vertex lies on none of the facets of $T$.

These labels have rank $k$. Each maximal label determines the basis by complementation and hence determines the vertex. The remaining [connectivity requirement][label] is that all vertices carrying any given $T$ must be connected among themselves by [bounded edges][graph].

## Why failure cannot occur sooner

If $T$ occurs at two distinct vertices, choose witnessing bases. Their union has size at most $n-|T|$, so they share at least $d-k+|T|$ independent tight facets. When $|T|\ge k-1$, the vertices must be adjacent. Their shared equalities cut out a face of dimension at most one, and a one-dimensional face with two distinct vertices is the segment between them. Thus every such carrier is a clique. The empty label occurs everywhere and the whole graph is connected. This settles $k\le2$.

For a bounded polytope, a singleton $T=\{H\}$ also has a connected carrier, even at nonsimple vertices. Maximize the slack of facet $H$. Every vertex not maximizing it has a strictly improving neighbor, since incident edge directions generate the feasible cone at the vertex. To see this, slice the cone close to the vertex by a hyperplane separating that vertex from the others. Each point of the slice is a convex combination of its vertices, one on each incident edge. The first improving step has positive slack, so every subsequent vertex carries $T$. The maximizing face has positive slack throughout and its graph is connected. This argument includes starting vertices on $H$ with an alternative basis avoiding $H$. Together with the clique test it settles $k\le3$ for bounded polytopes.

## Unbounded example at excess three

Take the epigraph
$$
y\ge 2i x-i^2,\qquad 0\le i\le4,\quad i\text{ integral}.
$$
The highest line at $x$ is indexed by a nearest integer in the given range, since $2ix-i^2=x^2-(x-i)^2$. All five inequalities give facets. Its bounded-edge graph is the four-vertex path with tight pairs $01,12,23,34$ in that order. Avoiding facet 2 leaves precisely the two ends, at distance three. Taking the product with a nonnegative orthant of dimension $d-2$ adds that many dimensions and facets, preserving the graph and the example.

## Bounded example at excess four

In dimension $d$ use $q=d-2$ extra variables and take
$$
0\le x_i\le 2\quad(1\le i\le3),\qquad z_j\ge0\quad(1\le j\le q),\qquad
\sum_i x_i+\sum_j z_j=3.
$$
The equation gives the affine hull. Each individual bound can be made tight with all others strict, by distributing the remaining sum among the free coordinates. There are $d+4$ facets. At a vertex at most one coordinate can be away from its bounds, since two such coordinates allow a transfer in either direction. At least one must be away since three is odd. Thus every vertex is simple. The vertices are exactly the following, with unlisted coordinates zero.

* Six vertices $A_{ih}$ with $x_i=2$ and $x_h=1$ for $i\ne h$.
* Vertices $B_{ij}$ with $x_i=2$ and $z_j=1$.
* Vertices $C_j$ with $z_j=3$.

The $A$ vertices form a hexagon on $z=0$. For each $j$, every $A_{ih}$ is adjacent to $B_{ij}$, which is adjacent to $C_j$. The $C$ vertices form a clique. These edges follow by counting shared tight bounds. They give distance at most three between every pair, using the hexagon for two $A$ vertices and the same $j$ as the target for a path from $A$ to $B$.

Avoid the two opposite bounds on $x_1$. The only survivors have $x=(1,2,0)$ or $(1,0,2)$ and $z=0$. Their tight sets share all $d-2$ lower bounds on $z$ and differ by two bounds on each side. Each edge exchanges just one bound. A path of length two would therefore retain all the common bounds at the middle vertex, keeping the path on the hexagon. There the two survivors are opposite, so their distance is exactly three. From either survivor the proposed label occurs at distances zero and three alone, violating [distance-layer convexity][layers].

## Impact and checks

The [actual labeling][actual] keeps the independent tight sets. Its connectivity comes from the face on which the chosen equalities hold. Avoidance has no corresponding face argument. The examples rule out the substitution even if one needs only the layers up to the diameter. They do not contradict any of the paper's diameter bounds.

[The exact check](complement.py) intersects rational lines and tests every subset of the facets for both polygon families through 14 facets. For the bounded slices it solves all choices of tight bounds and checks every distance in dimensions 2 through 24. Compare [the output](complement.log) with `python3 -I -B complement.py`. The arguments for all dimensions are written proofs.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/diameter.tex#L30-L47
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra.lean#L22-L47
[label]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/DistanceLayers.lean#L16-L24
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/Polyhedra.lean#L27-L42
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/DistanceLayers.lean#L55-L76
[actual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra.lean#L49-L61
