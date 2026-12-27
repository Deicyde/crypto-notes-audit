# Note 219 · Why a single basis cannot replace the full label

**Even with a fixed starting vertex, the distance argument can require exponentially many bases at one vertex.** For every $d\ge4$ there is an unbounded polyhedron of dimension $d$ and graph diameter exactly five. At one vertex only $2d-2$ facets are tight, but the proof needs at least $2^{d-3}$ bases there if we record the subsets of selected tight bases. This count is sharp for the example. At dimension eight the minimum is 32.

**Theorem 1.1 survives.** The [paper][paper] and [Lean][labels] keep every independent set of tight facets. They pass this test. The [earlier check of finding 74](README.md) showed that a pivot rule can change bases forever at one vertex. This tests a separate risk in the same reduction. Keeping one basis per vertex could destroy the [intermediate-layer property][layers] even when every graph distance is correct.

## What is forced

A basis here means $d$ tight inequalities with independent normals. Choose at least one basis per vertex and give the vertex every subset of each selected basis as a label. Let layer $i$ collect the labels at graph distance $i$ from a fixed vertex $R$, using [Lean's indexing][bfs].

Write $p=d-2$. For each sign vector $v\in\{-1,1\}^p$, our example has a pair of simple vertices $a_v,b_v$ at distances three and five. They share a set $A_v$ of $p$ facets, one of two choices in each coordinate. Both vertices have unique bases, so the label $A_v$ cannot be dropped at either end. **The only vertex at distance four is $O$.** Each $A_v$ must therefore occur at $O$.

The $2p$ coordinate normals there have rank $p+1$. A basis can use both signs in at most one coordinate, since the two normals in each pair have the same sum. It covers at most two of the $2^p$ sign patterns. This forces $2^{p-1}$ bases at $O$, even if the basis choices can depend on $R$. The cost is exponential in dimension. The total number of facets in this family also grows exponentially in dimension.

## An explicit polyhedron

Use variables $(x,t,w)\in\mathbb R^p\times\mathbb R^2$. Put $c=1-1/(2p)$. The rows below are the [finite inequalities][definition]. Both signs are used at every coordinate, and the last two rows are imposed for every sign vector $v$.

$$
\begin{aligned}
 B:&\quad w\ge0, & T:&\quad t\ge w/4,\\
 L_i^\pm:&\quad \pm x_i\le t, & U_i^\pm:&\quad \pm x_i+t\le 2(1+w),\\
 C_v:&\quad v\cdot x\le (p-1/2)(1+w),\\
 G_v:&\quad v\cdot x-(p+1)t+3w/8\le1/8 .
\end{aligned}
$$

Here $A_v=\{L_i^{v_i}:1\le i\le p\}$. The point $(0,1,1)$ satisfies every row strictly. The ray $(0,w/2,w)$ for $w\ge0$ proves unboundedness. All the rows define distinct facets. Indeed each occurs at a vertex with exactly $d$ independent tight rows, as seen below. At such a vertex, independence lets us keep one equality while making the other tight inequalities strict. This gives a relative interior point on that facet.

### The bounded face $B$

At $w=0$, before imposing $C_v$, we have a bipyramid over the cube at $t=1$, with apices $O=(0,0,0)$ and $R=(0,2,0)$. Every $G_v$ is slack there. The row $C_v$ cuts off just the equatorial vertex $(v,1,0)$. The parts removed by these cuts are disjoint since $|x_i|\le1$ and $(v+u)\cdot x\le2p-2$ for distinct $v,u$. Cutting off a vertex introduces one new vertex on each edge from it. This follows by intersecting the cutting plane with the old faces. A point in the relative interior of a face of dimension at least two still has a free direction.

The following table lists the vertices and distances, including the new vertices outside $B$ established below. In $s_{v,i}$ replace coordinate $i$ of $v$ by $v_i/2$.

| Distance | Vertex | Coordinates |
| ---: | --- | --- |
| 0 | $R$ | $(0,2,0)$ |
| 1 | $r_v$ | $(cv,2-c,0)$ |
| 2 | $s_{v,i}$ | $(v_1,\dots,v_i/2,\dots,v_p,1,0)$ |
| 3 | $a_v$ | $(cv,c,0)$ |
| 4 | $O$ | $(0,0,0)$ |
| 5 | $b_v$ | $(v/4,1/4,1)$ |

To verify distances one can use the rank of the common tight rows. At a segment midpoint these are exactly the tight rows. All other inequalities have slack, so the smallest face there has dimension $d$ minus this rank. Distinct vertices are adjacent precisely at rank $d-1$.

The neighbors of $R$ in $B$ are exactly the $r_v$, and those of $O$ in $B$ are exactly the $a_v$. The vertices $r_v,a_v$ are simple, with $B,C_v$ and all matching upper or lower rows respectively. Each $s_{v,i}$ is adjacent to both $r_v$ and $a_v$. For example it shares $B,C_v$ and the $p-1$ matching lower rows away from $i$ with $a_v$. No $r_v$ is adjacent to any $a_u$, since they share at most $B$ and one cut. This gives the first five distances inside $B$.

### Outside the face

At $w>0$, if $T$ and every $G_v$ are slack, varying $(x,t)$ proportionally to $1+w$ gives a segment through the point. If $T$ is tight and every $G_v$ slack, the upper rows and all $C_v$ have slack, so varying $(x,t)$ proportionally to $w$ works. Neither case gives a vertex.

If $G_v$ is tight then $t<3w/8$, by $v\cdot x\le pt$. So all $U,C$ rows are slack. Two $G$ rows cannot both be tight, since for distinct $v,u$ the sum of their left sides is at most $-4t+3w/4\le -w/4$. A vertex needs $p+2$ independent tight rows, forcing $T$ and one lower row per coordinate in addition to $G_v$. Then $x=tu$ for some sign vector $u$. For $u\ne v$ the left side of $G_v$ is at most $-3t+3w/8<0$. Thus $u=v$ and the equations give $b_v$.

The tight rows at $b_v$ are exactly $A_v,T,G_v$, independent since they determine the point. Its only neighbor is $O$. A different $b_u$ shares at most $p$ rows, and a point of $B$ other than $O$ can share only lower rows. This proves the distance table in the full graph. Inside $B$ every pair has distance at most four by routing via $O$ or $R$ and using the symmetry $t\mapsto2-t$. Outside $B$ all the new vertices are leaves of $O$. The diameter is five.

## The exact minimum still suffices for Lean's connectivity test

Keep every basis at every vertex except $O$. At $O$ pair sign vectors differing only in coordinate one. For each pair take the union of their lower rows and add $T$. These are $p+2$ independent rows. The opposing pair fixes $t,x_1$, the other lower rows fix the remaining $x_i$, and $T$ fixes $w$. Thus $2^{p-1}$ bases suffice for the required patterns.

For comparison the unabridged label at $O$ has $(p+1)2^p$ full bases. A basis can take both $B,T$ and one lower row per coordinate. Otherwise it takes exactly one of $B,T$, both lower rows at one coordinate and one lower row at every other coordinate. These two cases give $2^p$ and $p2^p$ choices respectively.

At other vertices retain all bases. The smaller selection at $O$ satisfies the stronger [connected-label condition][connected] for **all** starting vertices. A label involving a $G_v$ occurs only at $b_v$.

* For any shared label containing $T$, the only possible vertices are $O$ and leaves. Whenever two different leaves share it, the remaining rows in the label are a subset of a matching pattern, so it occurs at $O$.
* For a label consisting only of compatible lower rows, it occurs at $O$. Each incident leaf connects there directly. Within $B$ the vertices sharing those rows connect to $O$ by the [face walk][walk]. Opposite lower rows can occur together only at $O$.
* A label using $B$, an upper row or a $C$ row is confined to $B$. If it includes an upper or $C$ row, the corresponding face avoids $O$ and the ordinary face walk works. Only the case of $B$ with lower rows alone might need a detour around the deleted label at $O$. With no lower rows, the distance table gives connectivity after removing $O$. With at least one lower row, the matching sign vectors form a subcube. The corresponding $a_v$ connect along each free coordinate $i$ by the path through $s_{v,i}$ and $s_{u,i}$, for $u$ obtained by flipping that coordinate. The middle edge is the surviving part of the cube edge. Every other vertex of this face apart from $O$ is one of these intermediate points.

Each maximal label is a full basis and still determines its vertex. This proves sharpness within the stated choice of labels. It gives no lower bound for arbitrary ways of encoding a polyhedron or for finding a path. The actual [passage to the diameter][bound] never selects one basis.

## Reproduction and limits

Run the [exact checker](basis_paths.py) and compare with the [log](basis_paths.log).

~~~sh
python3 -B basis_paths.py | diff -u basis_paths.log -
~~~

At dimensions four and five it enumerates every full-rank intersection and checks feasibility. Through dimension eight it checks the displayed points, computes the graph by integer rank, checks the diameter from every starting vertex, finds the displayed distance layers, enumerates tight bases and checks connectivity of every retained label. The deductions in general dimension are written proofs. No upstream Lean build was needed for this check.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/diameter.tex#L27-L46
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/Polyhedra.lean#L20-L35
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Definitions/LayerSystems.lean#L36-L45
[labels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra.lean#L18-L55
[bfs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/DistanceLayers.lean#L45-L70
[connected]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/DistanceLayers.lean#L16-L24
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra/Simplex.lean#L104-L125
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Polyhedra.lean#L62-L78
