# Note 215 · Can a branch in the grid construction break apart?

**Yes, into arbitrarily many pieces on one fixed drawing of a seven-cycle.** The drawing meets the hypotheses of [Corollary 1.5][paper] at $k=1$. The [formal proof][conclusion] still works. Each branch has a distinguished component containing all the edge ends it needs. Keeping just those components yields an ordinary minor in the same grid.

## What the formal witness promises

A conventional minor model assigns each vertex a disjoint, nonempty, connected set of host vertices. The [Lean structure][minor] instead assigns disjoint sets, roots and distinct host edges. Each selected edge end has to be reachable from its assigned root **inside** the corresponding set. This forces the root into the set for every incident vertex by [the definition of reachability][reach]. It leaves extra components unconstrained.

There is a second distinction. Two isolated vertices can be certified in a one-vertex grid, by taking both sets empty, both roots equal and the edge assignment empty. An ordinary minor cannot have more vertices than its host.

For a nonempty host, the formal certificate is equivalent to a conventional model of the graph with isolates removed, with the same direction requirements for selected edges. In one direction, retain only each incident vertex's root component. The paths to every selected edge end survive, since each prefix of each path is itself a path from the root. In the other direction choose any root in each connected set, then give isolates empty sets and arbitrary roots.

The [drawing construction][stars] also handles isolates. Each star contains its vertex point, and [rounding the constant path][pixels] puts its pixel into the star's root component. Thus even an isolated vertex has a nonempty branch there. The [abstract link lemma][branches] alone lacks this extra fact for isolates.

## A genuine drawing with disconnected branches

Place the vertices in cyclic order at

$$
u=(1,1),\quad v=(2,0),\quad (3,0),\quad (3,2),\quad (2,2),\quad (1,2),\quad (1,3/2).
$$

Draw each arc in cyclic order, using straight segments except from $u$ to $v$. For this arc use one third of the time for each piece.

1. Go vertically from $u$ to $(1,1/64)$.
2. Follow the graph of $f$ from right to left until $(0,0)$.
3. Go horizontally to $v$.

Set $f(0)=0$. On $r\le x\le2r$, where $r=2^{-j}$ and $j=1,2,\ldots$, set

$$
f(x)=\max\left\{\frac{r(3x-2r)}{64},\;\frac r8-\frac12\left|x-\frac{3r}2\right|\right\}.
$$

The first term interpolates the endpoint values of $x^2/64$. The second gives a triangular peak. The formulas agree at the joins, tend to zero at the origin and give a positive height for $x>0$. The middle third is a simple continuous arc with strictly decreasing horizontal coordinate. The three pieces meet only at their prescribed joins, and the rest of the cycle stays out of the way. These are [the required drawing conditions][drawing]. Subdividing the far vertical edge into $4k-3$ segments gives the same test at odd girth $4k+3$ for every $k\ge1$ once the grid is sufficiently fine.

## Counting the pieces, including the extra grid corners

Use the [source's rounding rule][floor] with box bound $3$, mesh $h=1/H$ and $H=16\cdot4^t$ for integer $t\ge2$. The gap parameter $3h$ is admissible. For the seven-cycle, every disjoint pair of stars and middle thirds is separated by at least $1/64$ in the maximum norm. This follows by enclosing the wavy middle third in $[0,1]\times[0,1/8]$ and checking the remaining horizontal and vertical pieces. The [script](drawing.py) checks all 77 required pairs. After a common translation, the pixel coordinates are the floors of the coordinates divided by $h$.

The [branch formula][branches] gives $u$ the component of its vertical star and the pixels of its outgoing middle third **except** those in the root component of $v$'s star. That star is horizontal and removes precisely row zero from the middle third. The vertical star lies in column $H$.

In units of $h$, the set of horizontal coordinates where the middle third reaches height at least one is the union of

$$
[H/2^{t-1},H]\quad\text{and}\quad
[5R/4+2,\;7R/4-2],\qquad R=H/2^j,\quad t\le j\le2t+1.
$$

The first interval comes from the increasing interpolation term. Each remaining interval is the part of a triangular peak at height at least one, including a singleton when $R=8$. Smaller peaks are too low.

For each such interval $[L,U]$, the surviving pixels it generates occupy exactly the columns $L-1$ through $U$. Indeed, [the extra corners][pixels] may take the row from a point on the interval and the column from a point less than one mesh step away. This allows only those columns. Column $L-1$ occurs by taking the companion point half a step left of $L$, since $f$ has Lipschitz constant $1/2$. Every other column occurs on the arc itself.

Each interval gives one connected piece. Its own arc pixels can be joined using the same two-step walks as in the source, with both chosen rows positive. Every extra corner taking its row from this interval is at most one horizontal step from the pixel supplying that row. The column ranges of distinct intervals have gaps, and only the rightmost meets the vertical star. **The raw branch therefore has exactly $t+3$ components.** At mesh $1/256$ they occupy columns 11–12, 21–26, 41–54, 81–110 and 127–256.

## Why duality survives

The [minor tension lemma][tension] lifts a potential by setting it constant on each assigned set. In the reverse direction it only has to recover endpoint values along paths from the roots. Values on other components can differ without changing any retained edge difference. Thus [passing a dual to this minor][inherit] works directly, and trimming offers an independent check. The drawing step supplies all vertices and edges needed by [planar duality][duality] and the homomorphism conclusion.

Run `python3 -I -B drawing.py` and compare [the transcript](drawing.log). The check scans integer abscissas through mesh $1/1048576$. This is exact for the column count because the level intervals have integral endpoints. The general component count is a written argument. [The companion proof](Planar.md) checks the general trimming argument in Lean.

A second check enumerates the two-dimensional set of pixels. For a column $i$, the point supplying the row may have any horizontal coordinate in $(i-1,i+2)$ within the domain, in mesh units. This is precisely the condition that some point in column $i$ be less than one step away horizontally. The Lipschitz bound then gives vertical proximity too. On each half of a dyadic interval the height is a maximum of two affine functions. The supremum occurs at an endpoint of the closure and the infimum can also occur at the intersection of the two lines. Exclude the top row when the supremum is integral and unattained. Add the vertical star and flood-fill by horizontal and vertical steps.

Run `python3 -I -B pixels.py` and compare [pixels.log](pixels.log). At mesh $1/256$ the [enumeration](pixels.py) finds 570 points, of which 480 lie in the root component. All five pieces touch row zero by a grid edge, but only one can supply a path from the root without leaving the branch. The check repeats through mesh $1/16384$. A separate enumeration splits the arc at every integer column and every integer height crossing, testing the split points individually and one point in each intervening interval. The triangular peaks cross integer heights at integer columns in these units. Between splits the row and the set of possible companion columns are constant. The two sets agree point by point on all four grids.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intro.tex#L84-L89
[conclusion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar.lean#L59-L78
[minor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar/Duality.lean#L55-L63
[reach]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar/Duality.lean#L16-L18
[stars]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar/GridMinor.lean#L49-L68
[pixels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar/Pixels.lean#L61-L92
[branches]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar/GridMinor.lean#L16-L47
[drawing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs/PlanarDefs.lean#L8-L24
[floor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar/Pixels.lean#L11-L30
[tension]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar/Duality.lean#L79-L101
[inherit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar/Duality.lean#L154-L159
[duality]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar.lean#L23-L33
