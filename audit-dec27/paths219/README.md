# Note 219 · A linear number of facets can force exponentially many bases

**With only $4d-5$ facets, a single vertex can still require $2^{d-3}$ bases in the distance argument of Lemma 9.2.** This holds for every $d≥4$ with a fixed starting vertex, and the count is exact in our family. In dimension eight we need 32 bases at one vertex of a polyhedron with 27 facets and diameter eight. For a bounded polytope the conclusion changes. At any one chosen vertex, one arbitrary basis suffices if we keep all bases elsewhere.

This rechecks [the earlier example](../../v1-audit/219/Paths.md), which used exponentially many facets. A basis here is a set of $d$ tight facets with independent normals in the affine hull. At each vertex we select a nonempty family of bases. Its labels are exactly the subsets of these selected bases. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/diameter.tex#L27-L46) and [formal labeling](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra.lean#L18-L55) retain **all** independent tight sets. They pass the test. Neither the [statement of Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Statements.lean#L17-L29) nor the [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/intro.tex#L7-L21) puts a bound on the number of labels needed to certify the diameter.

## A family with few inequalities

Set $p=d-2$. Use variables $(x,t,w)∈\mathbb R^p×\mathbb R^2$ and, for $1≤i≤p$, put
$$
c_i=\frac{p+i}{2p+1},\qquad a_i=\frac{c_i}{2-c_i}.
$$
The $c_i$ increase strictly from above $1/2$ to below $1$. Use the following rows, with both signs in each coordinate.
$$
\begin{aligned}
B &: w≥0, & T &: 4t≥w, & G &: 8t≥3w-1,\\
L_i^\pm &: \pm x_i≤t, & U_i^\pm &: \pm x_i≤a_i(2(1+w)-t).
\end{aligned}
$$
The point $(0,1,1)$ satisfies every row strictly. The ray $(0,w/2,w)$ for $w≥0$ proves unboundedness. Every row occurs among the $d$ independent tight rows at a simple vertex below. Hence each is a facet, since near such a vertex one can keep any one tight and make all the others strict. This gives $4p+3=4d-5$ facets under the [geometric definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/Polyhedra.lean#L20-L42).

Write $v∈\{-1,1\}^p$. There are exactly the following vertices. The last column gives the distance from $R$ in the graph of bounded edges.

| Vertex | Coordinates | Tight rows | Distance |
|---|---|---|---|
| $R$ | $(0,2,0)$ | $B$ and all upper rows | $0$ |
| $s_{i,v}$ | $w=0$, $t=c_i$, $x_j=v_j\min(t,a_j(2-t))$ | $B$, $U_j^{v_j}$ for $j≤i$, $L_j^{v_j}$ for $j≥i$ | $p+1-i$ |
| $O$ | $(0,0,0)$ | $B,T$ and all lower rows | $p+1$ |
| $b_v$ | $(v/4,1/4,1)$ | $T,G$ and $L_j^{v_j}$ for all $j$ | $p+2$ |

**Vertex check.** On $B$ one has $0≤t≤2$. Every coordinate of a vertex must be at an endpoint of its allowed interval. At intermediate $t$ these endpoints vary affinely between the breakpoints $c_i$, so only the breakpoints can give vertices. At each one the two matched rows in coordinate $i$ fix $t$ and $x_i$ and the remaining coordinates are fixed separately. At either end the box collapses and the displayed rows again determine a unique point.

For $w>0$ with $T,G$ slack, scale $(x,t)$ proportionally to $1+w$ for small changes of $w$ in both directions. If either row is tight then $t<3(1+w)/8$. All upper rows are therefore slack, since their first breakpoint is $c_1(1+w)$. With just one of $T,G$ tight, vary $w$ along that equality and scale $x$ proportionally to $t>0$. Again we have a segment. With both tight the values of $w,t$ are fixed and each choice of endpoints gives precisely $b_v$. These points and the $s_{i,v}$ are simple.

**Distance check.** At the midpoint of two vertices the common tight rows determine the minimal face. It has dimension $d$ minus the rank of those rows, since all other rows have slack there. Thus the vertices are adjacent exactly at rank $d-1=p+1$.

* For $i<j$, the two slices share at most $1+i+(p-j+1)=d-(j-i)$ rows. Consecutive slices with the same signs attain $d-1$ independent rows, one per coordinate together with $B$.
* $R$ meets only the last slice $i=p$ by edges, and $O$ meets only the first slice $i=1$ within $B$. In both cases every sign choice gives an edge. The two apices share just $B$.
* Each $b_v$ meets $O$ by an edge using $T$ and its $p$ lower rows. It can share at most $p$ rows with any other vertex of $B$.

So no edge skips a level. For each sign pattern there is a path through every level in order. Any two vertices in $B$ can go via $R$ or $O$ in at most $p+1$ steps by choosing the shorter route. A vertex outside $B$ can reach any other vertex by way of $O$ in at most $p+2$ steps. This proves the distance table and the diameter $p+2=d$.

## The exact count at O

For each $v$, the simple vertices $s_{1,v},b_v$ force the label $A_v=\{L_i^{v_i}:1≤i≤p\}$ at distances $p$ and $p+2$. [Convexity of the layers](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/LayerSystems.lean#L36-L45) puts that label in the middle layer. In [the formal indexing](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/DistanceLayers.lean#L45-L70) the only possible owner is $O$. A basis at $O$ cannot take both signs at two different coordinates, since the two pairs have the same sum of normals. Thus it can cover at most two of the $2^p$ patterns. This forces at least $2^{p-1}$ bases.

Keep all bases elsewhere, and at $O$ choose both signs at coordinate 1, one at every other coordinate, and $T$. Each such set is independent. It fixes $t,x_1$, then every remaining coordinate and $w$. This gives exactly $2^{p-1}$ choices and covers all patterns. In fact it preserves the [connected-label condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/DistanceLayers.lean#L16-L24) for **every** root.

Only labels lost at $O$ need checking. A label containing opposite lower rows can occur only at $O$. A compatible choice of lower rows with or without $T$ is retained. So the only deleted labels that can still occur elsewhere are $B$ together with a compatible set of lower rows.

* With no lower rows, all remaining vertices of $B$ connect through $R$.
* If the specified coordinate set is nonempty, let $m$ be its least index. The remaining vertices are the slices $1≤i≤m$ with the prescribed signs, joined for each sign pattern by consecutive edges. At slice $i$, flipping any single free coordinate other than $i$ is an edge, since this loses just one row at a simple vertex. Thus we can flip each free coordinate other than 1 at slice 1. If coordinate 1 is free, then $m≥2$, so we can flip it at slice 2.

All maximal labels are full bases and still determine their vertices. This proves sharpness for the stated selection rule. There is no claim about the size of a compressed representation or the work needed to find a path.

## What changes for bounded polytopes?

For a bounded polytope pick any single vertex $z$ and keep an arbitrary one of its bases, leaving the other vertices unchanged. If a label is lost at $z$, it remains on every other vertex of its supporting face. Whenever at least two remain, choose a linear objective on the face with unique maximum at $z$ and distinct values on the vertices. A small perturbation of a functional exposing $z$ does this, since there are finitely many vertices. Rank them by the resulting objective.

From any vertex other than the unique minimum there is a strictly descending edge of the face. For example, point toward the minimum and use the [improving ray](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Simplex.lean#L31-L59) for the negative objective. Boundedness ensures every such ray is [blocked at an edge endpoint](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Simplex.lean#L61-L89). A descending route starting away from $z$ can never hit that maximum. Every remaining vertex can therefore reach the same minimum without leaving the label. This proves connectivity after the deletion. The maximal labels still have size $d$ and determine their vertices. The [simultaneous comparison](../bounded219/README.md) shows that in dimension six the maximum number of bases required at a vertex can be arbitrarily large even on bounded polytopes of diameter five.

The unbounded example shows why this distinction matters. In the face $A_v$ the only vertices are $s_{1,v},O,b_v$. Removing the middle one disconnects the other two. The [original walk](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Simplex.lean#L93-L125) may use that middle vertex. The [diameter bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra.lean#L62-L78) applies the full labeling and needs no deletion argument.

## Reproduction and scope

Run `sh audit-dec27/paths219/replay.sh` from the audit root with Lean 4.34.1 and Python 3.10 or newer. The [runner](replay.sh) compares [twelve axiom reports](expected.log) and [five exact finite checks](boxes.log).

* [Cover.lean](Cover.lean) proves the lower count from the three layer conditions and the matching pattern cover. It rules out dependent pairs using integer relations, which suffice for that obstruction.
* [Distance.lean](Distance.lean) proves the distances and diameter bound in the level model with matching vertical edges and arbitrary edges within levels. [Detour.lean](Detour.lean) proves the deletion argument from the descending neighbor property.
* [boxes.py](boxes.py) enumerates every full-rank intersection through dimension six. Through dimension eight it checks the displayed points, computes adjacency from common ranks, tests all starting vertices and verifies connectivity of every retained label.

The Lean files are standalone finite models. The geometric arguments identifying the vertices, edges and facets for general dimension and applying the bounded descent lemma are written proofs. The upstream Mathlib project is not rebuilt.
