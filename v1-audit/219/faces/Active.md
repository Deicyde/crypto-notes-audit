# Note 219 · Can two farthest vertices share a full set of independent facet normals?

**Yes in the ambient space.** In dimension 17 we get two vertices at distance seven sharing 17 distinct facets with 17 linearly independent ambient normals. They would receive a common label of size 17 if we tested independence before restricting to the affine hull. A maximal label is supposed to determine a unique vertex. The [paper][paper] works in intrinsic coordinates. [Lean][along] restricts the directions to the affine hull, where the rank of these 17 normals is only ten. **The reduction survives.**

## The sharp dimension test

Take $d\ge4$, $c\ge d$ and $n\ge c+2$. Among pointed $d$-dimensional polyhedra with at most $n$ facets and pairs of distinct vertices on exactly $c$ common facets, the largest possible dimension of the smallest face containing the pair is

$$
h=\min\{d-3,\lfloor(n-c)/2\rfloor\}.
$$

This counts distinct geometric facets, even if the input repeats inequalities. Choose one inequality per facet in the affine hull. At the midpoint, precisely the common facets are tight. If the rank of their restricted normals is $r$, the face has dimension $d-r$. All other rows have slack there, so small displacements in any common kernel direction are possible in both directions. This also [identifies the face][span] as the smallest one containing the endpoints.

* Each endpoint needs rank $d$ by the [vertex criterion][vertex]. Each therefore requires at least $d-r$ additional tight rows. The two sets of additional rows are disjoint, giving $n\ge c+2(d-r)$.
* The $c$ common normals have rank at least three. Normalize each to take value one on the vector from a relative interior point to the midpoint. In rank at most two, the normalized vectors lie on a line or at a point. With $c\ge4$, one is a convex combination of the others. Since the corresponding equations agree at the midpoint after subtracting their right sides, that inequality is implied by the others, contradicting irredundancy.

The distinction also sharpens the distance count for these endpoints. Choose a basis $T$ of the common restricted normals. Every [distance layer][layers] from one endpoint through the other contains $T$, by convexity. Taking its [link][link] throughout gives a [layer system][minor] of the same length. Its rank is at most $d-r$, but its support omits **all** $c$ common rows. Rows in $T$ are excluded by disjointness. Every other common row is in their span, so cannot extend $T$ independently in any layer. Thus the distance is strictly less than $F(d-r,n-c)$. This uses different counts for the rank reduction and the number of symbols removed.

## A family attaining the bound

Put $q=d-h-3$ and $a=c-q\ge4$. Use the product of the following cone, a nonnegative orthant of dimension $q$ and the cube $[-1,1]^h$.

$$
C_a=\{(x,y,t):2ix-y-i^2 t\le0,\quad i=0,\ldots,a-1\}.
$$

The first three normals are independent and $(0,1,0)$ satisfies every row strictly, so the cone is pointed and full dimensional. The point $(i,i^2,1)$ gives slack $(i-j)^2$ on row $j$. Thus every row gives a separate facet. There are exactly $a+q+2h=c+2h$ facets in the product.

The only cone vertex is the origin, since every nonzero point can be scaled in both directions about itself. The same holds for the orthant. The [bounded-edge graph][graph] is exactly the cube graph. Two vertices differing in $b$ bits have a smallest common face of dimension $b$, obtained by keeping their agreed bits fixed and setting the cone and orthant coordinates to zero. They form an edge exactly for $b=1$. Opposite corners realize diameter $h$ and share exactly the $c$ facets of the first two factors. Unbounded rays add no shortcut.

## Making every common normal independent in the ambient space

For each $i=3,\ldots,a-1$ introduce a coordinate $z_i$, impose $z_i\le0$ and $-z_i\le0$, and add $z_i$ to the left side of cone row $i$. This changes neither the vertices nor their distances. The [minimal presentation inside the affine hull][trim] can discard all auxiliary equalities. It must retain every genuine facet row, since each has a relative interior witness with every other retained inequality strict. The [facet count][count] thus works even though the input now has $2(a-3)$ more inequalities.

The common normals now have ambient rank $c$. The new columns isolate all cone rows after the first three. Even the ambient dimension $d+a-3=c+h$ is minimal for such independence, because the joint kernel of the $c$ normals contains all $h$ face directions. After restricting to the affine hull, the auxiliary columns vanish and the rank falls to $q+3=d-h$.

In particular choose $q=h$, $d=c=2h+3$ and $n=4h+3$. This puts the example strictly below $2d$ facets. A test using ambient independence and a size cap of $d$ would put the same maximal label at opposite ends, however large $h$ is. The actual [independent labels][labels] reject it. The [walk proof][walk] also checks that an improving ray is blocked before using it as a bounded edge, since otherwise every row tight at the target would be nonincreasing along the ray. These are the two checks needed before applying the diameter bound.

[The integer check](active.py) verifies the facet witnesses, both ranks and the dimension formula for 429 parameter triples. For $h=1$ through $7$ in the last family it computes ranks for every vertex pair and runs breadth-first search from a corner. The general result above is a written argument. Run `python3 -I -B active.py` with Python 3.10 or later and compare [active.log](active.log).

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/diameter.tex#L29-L46
[along]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Inequalities.lean#L55-L69
[span]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Inequalities.lean#L141-L165
[vertex]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Inequalities.lean#L180-L187
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/Polyhedra.lean#L24-L39
[trim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Facets.lean#L15-L32
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Facets.lean#L65-L105
[labels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra.lean#L21-L56
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Simplex.lean#L93-L125
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/DistanceLayers.lean#L54-L84
[link]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/LayerSystems.lean#L24-L34
[minor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Minors.lean#L124-L129
