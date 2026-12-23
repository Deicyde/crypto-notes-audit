# Note 219 · A one-edge route and a six-pivot cycle

**I found no failure in the passage from a geometric polyhedron to the stated diameter bound.** The wording about the simplex method in [Section 9.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/diameter.tex#L27-L31) admits a stronger reading than the proof needs. A unique optimum need not make every basis implementation terminate. The bounded example below has a unique optimum one edge away and a standard pivot rule that never leaves the starting vertex.

The [introduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/intro.tex#L19-L22) explicitly says it supplies no pivot rule. The [Lean comments](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Simplex.lean#L3-L9) also explain that the proof uses improving edge directions and avoids choosing a basis. Read in that geometric sense, the sentence is sound.

## A bounded test in the paper's dimensions

Use the four variables and cycling pattern in [Chvátal's example, reproduced in these Cornell notes](https://people.orie.cornell.edu/miketodd/or630/SimplexCyclingExample.pdf). We add a bound on their sum to make the region compact and rescale the rows so that the objective is exactly the one in the Lean argument.

Let $x\ge0$ and impose four more inequalities, in order,

$$
\begin{aligned}
(x_1-11x_2-5x_3+18x_4)/2&\le0,\\
(x_1-3x_2-x_3+2x_4)/2&\le0,\\
x_1/18&\le1/18,\\
x_1+x_2+x_3+x_4&\le3.
\end{aligned}
$$

For the geometric description, write the four nonnegativity rows as $-x_1,-30x_2/18,-x_3,-42x_4/18\le0$, numbered 5 through 8. At $v=(1,0,1,0)$ precisely rows 2, 3, 6 and 8 are tight. The sum of their left sides is

$$
c(x)=(10x_1-57x_2-9x_3-24x_4)/18.
$$

For all feasible points $c(x)\le1/18$. Equality requires all four rows to be tight, giving exactly $v$. The origin and $v$ have rows 2, 6 and 8 in common. Their simultaneous equality gives $x_2=x_4=0$ and $x_1=x_3$, so the face is the entire segment $[0,v]$. The endpoints are adjacent and the objective increases along it.

In the simplex tableau impose nonnegativity as variable bounds and add slack **variables** $x_5,\ldots,x_8$ for the first four rows. Start with those slacks basic. Take the variable with greatest positive reduced cost, then the minimum ratio for leaving, resolving ties by the smallest variable index. The reduced cost is the potential gain per unit of movement.

| Enter | Leave | Reduced cost | Allowed movement |
|---:|---:|---:|---:|
| 1 | 5 | 5/9 | 0 |
| 2 | 6 | 53/18 | 0 |
| 3 | 1 | 29/36 | 0 |
| 4 | 2 | 1 | 0 |
| 5 | 3 | 7/12 | 0 |
| 6 | 4 | 4/3 | 0 |

The ordered basis is back to $(5,6,7,8)$ with the same tableau. Every pivot has kept the point at zero. The cycle repeats.

[Exact rational verifier](pivots.py) · [output](pivots.log). Run `python3 -B pivots.py`. It enumerates the intersections of four independent active rows, checks dimension four and eight distinct facets, and finds 14 vertices, 30 edges and diameter three. Two distinct vertices are adjacent exactly when their common active rows have rank three, since their midpoint has exactly those rows active. The script checks a strict improving neighbor preserving every common tight row for all 182 ordered pairs of distinct vertices. It also builds the independent labels and verifies every distance-layer sequence.

**Suggested clarification.** For a linear objective with a unique maximizing vertex, each other vertex has a strictly improving adjacent vertex. Since there are finitely many vertices, following strictly improving edges reaches the maximizer.

## Does the formal theorem include the usual polyhedra?

1. **Actual input and face definitions.** The [geometric definitions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/Polyhedra.lean#L20-L42) use finitely many real linear inequalities, affine dimension via the span of differences, and nonempty exposed faces of codimension one as facets. The ambient dimension need not equal the affine dimension. The graph connects two distinct exposed points exactly when their segment is exposed. Bounded edges are the only one-dimensional faces with two endpoints. For polyhedra [extreme points coincide with exposed points](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Examples/Geometry.lean#L18-L29).
2. **Facets and redundant constraints.** The [irredundant system](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Facets.lean#L15-L34) cuts out the region inside its affine hull. A shortest description there has a relative interior point and a point witnessing each row alone as tight. [Distinct rows give distinct facets and all facets are accounted for](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Facets.lean#L64-L105). Affine hull equations do not inflate the rank or consume labels. The formal proof allows fewer than $n$ rows, avoiding the paper's harmless duplication of a facet.
3. **Unbounded and nonsimple cases.** At a vertex the [tight rows leave no direction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Inequalities.lean#L180-L195) in the span of the region. To reach a target vertex, the proof maximizes the sum of its tight forms. A strict improving direction can be chosen [on an extreme ray](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Simplex.lean#L31-L59). Since the sum increases, some target row increases and blocks that ray at finite positive distance. The [edge and neighbor lemmas](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Simplex.lean#L61-L113) preserve the common tight rows. A [finite maximization](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Simplex.lean#L115-L125) gives connectivity within the face. No basis termination assumption enters.
4. **Labels and distance layers.** [Independent active subsets](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra.lean#L20-L59) have size at most $d$, even when more than $d$ rows are tight. A maximal such subset leaves zero directions and identifies a single point. At the origin of the example six rows are tight. Counting every tight row would break the rank bound. The independence condition avoids this. A [walk cannot skip an intermediate distance](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/DistanceLayers.lean#L26-L41). If a label is maximal in a union at one distance, it is maximal at any vertex there carrying it. Thus [maximal labels cannot recur in distinct layers](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/DistanceLayers.lean#L55-L83).
5. **Strict inequalities and degenerate inputs.** For vertices at distance $s$, there are $s+1$ layers. [The maximum length exists and is positive](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/LargestLength.lean#L16-L41). Every distance is consequently at most $F-1$, which explains why [the supremum remains strictly below $F$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/DistanceLayers.lean#L86-L96) even over all ambient dimensions. Pointed means having a vertex in [the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/intro.tex#L7-L11), exactly the restriction on $\Delta$. A vertex forces $n\ge d$ by [the dimension argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra.lean#L62-L79). No-vertex inputs make a claim about every pair of vertices vacuous, and they never enter $\Delta$. For admissible $n\ge d$ the orthant supplies a pointed example. Because permitted diameters are integers bounded by $F-1$, the supremum is also a maximum.
6. **Final quantifiers.** [The statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Statements.lean#L17-L30) quantify over all indicated dimensions, with one cutoff in $d$ for each positive tolerance, independent of $n\ge d$. [The uniform proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Recursion.lean#L108-L126) bounds the overhead using $\log n\ge\log d$. [The last step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Main.lean#L14-L50) uses the floor of a real upper bound on the integer $F$, and constructs an actual path for the abstract's claim when $d\ge2$.

The [numerical comparisons](Costs.md) check the informal crossover points and the strict inequalities at $d=2^{4000}$. A [separate argument](Rounds.md) improves the leading constant. These are source-level checks and independent deductions. We did not rebuild the full upstream Mathlib project.
