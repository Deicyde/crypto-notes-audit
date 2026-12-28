# Note 219 · Staying in a common facet can cost almost one edge per facet

**With 20 facets in dimension three, two vertices realizing the diameter can be 2 edges apart in the graph and 17 edges apart inside their common facet.** Every shortest path then leaves that facet. The [proof of Lemma 9.2][paper] survives because it needs a walk staying inside, however long. The [graph definition][definition] allows unbounded polyhedra and counts only bounded edges.

## Sharp gaps

For a pointed three-dimensional polyhedron with $n\ge5$ facets, choose two vertices in one facet. Subtract their ambient graph distance from their distance along the facet. These are the largest possible differences.

| Class | Maximum difference |
|---|---|
| All | $n-5$ |
| Simple | $\max(0,n-6)$ |
| Bounded | $\lfloor(n-1)/2\rfloor-2$ |
| Bounded and simple | $\max(0,\lfloor(n-1)/2\rfloor-3)$ |

Each side of the facet comes from another facet, which can contribute only one side by convexity. A bounded polygon with $k\le n-1$ sides gives a cycle of diameter $\lfloor k/2\rfloor$. An unbounded pointed polygon has two unbounded sides and its bounded edges form a path of length $k-2$. Ambient adjacency of two vertices on the facet implies adjacency there. Therefore any positive gap requires ambient distance at least two.

For a simple polyhedron any positive gap requires ambient distance at least three. Suppose a two-edge shortcut went through a vertex outside the facet. At a simple three-dimensional vertex every pair of incident edges shares a facet, as the three independent active inequalities give a local orthant. That other facet intersects the original facet in a face containing both endpoints. Two distinct vertices in such an intersection are adjacent, a contradiction.

## Examples attaining the bounds

**Unbounded pyramid.** Put $m=n-3$ and use coordinates $(x,t,z)$ with

$$
 t\le1,\qquad 0\le x\le mt,\qquad
 z\ge (2i+1)x-i(i+1)t\quad(0\le i<m).
$$

At $t=1$ the lower boundary joins $(i,1,i^2)$ in order for $0\le i\le m$, with vertical rays at each end. Consecutive lines intersect at the indicated integers and their slopes increase. At $t=0$ only the vertical ray from the origin remains. Every slice with $0<t<1$ is a scaled copy of the base. Hence the vertices are the base vertices and the origin. Each side of the base gives a distinct side facet through the origin, and adjacent side facets meet along a segment to a base vertex. The graph consists of the path plus an apex adjacent to every vertex. Its two end vertices realize the diameter two, while the path inside the base has length $m$.

**Bounded pyramid.** Use the same lower inequalities with $m=n-2$ and replace the two bounds on $x$ by $z\le mx$. The first and last lower inequalities then imply $0\le x\le mt$. The base is now a cycle with $n-1$ vertices. Taking vertices farthest apart on the cycle gives the claimed gap, again on a diameter pair.

**Simple examples.** Start with five facets in coordinates $(x,y,z)$ given by

$$
 x,y,z\ge0,\qquad x+y\le1,\qquad z\ge2(x+y)-1.
$$

On $y=0$ the bounded path from $A=(0,0,0)$ to $B=(1,0,1)$ goes through $(1/2,0,0)$. Outside this facet there is a three-edge route through $(0,1/2,0)$ and $(0,1,1)$. The five listed points are the vertices, each meeting exactly three facets. Repeatedly cut off the current neighbor of $A$ on the bounded path. Each cut adds one facet and one edge to the path, preserving simplicity and the outside route. For a bounded example start with the triangular prism obtained by replacing the last inequality with $z\le1$. The same $A,B$ are opposite corners of a rectangle and the outside route goes through $(0,1,0)$ and $(0,1,1)$. Alternate cuts between the two neighbors of $A$ on the rectangle's evolving boundary, keeping the two arc lengths within one of each other.

In either case sum the three slacks at the vertex to be removed and require this sum to be at least half its smallest value at any other vertex. The three slacks give local orthant coordinates. All three incident edges at the cut vertex are bounded, so the cutting plane intersects each before its next vertex. Their three intersections span the entire cutting triangle in the orthant. This replaces just the one corner and keeps all old facets. The upper-bound argument rules out any shorter shortcut once the distance inside the facet exceeds two.

## Why the proof still works

[Lean constructs a walk][walk] preserving all the specified tight inequalities. [The labeling argument][labels] uses it for the vertices carrying one common set of independent inequalities. In [the step proving convexity of the layers][layers], the distances are all measured in the original graph from a fixed root. Along **any** walk they change by at most one at each step. Thus the shared label appears at every intermediate distance. In the unbounded pyramid with the root at one end, the distances along the entire base path are $0,1,2,2,\ldots,2$. The long path supplies the missing layer exactly as required.

[shortcut.py](shortcut.py) intersects all triples of bounding planes in exact rational arithmetic and uses independent common tight rows to detect edges. It checks facet dimensions, both distances and the interval condition from every root for these four families from 5 through 20 facets. Run `python3 -I -B shortcut.py` and compare [shortcut.log](shortcut.log). The general bounds and constructions above are written proofs.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/diameter.tex#L29-L47
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/Polyhedra.lean#L19-L40
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Simplex.lean#L115-L125
[labels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra.lean#L49-L56
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/DistanceLayers.lean#L55-L70
