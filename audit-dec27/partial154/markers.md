# Encoding the odd cuts by exposed vertices needs exponentially many vertices

This is a limitation of a possible reduction for [binary matching prices](../lifts154/README.md). It leaves open the size of a formulation that returns only the values and allows arbitrarily large coordinates. The argument below is a written proof using the [degree-three version of Theorem 5.3(b)][odd], proved in the source as [`oddSet_bound`][actual].

## The proposed encoding

Fix a sufficiently large even $n$ and the graph $\Gamma_n$ of that theorem, with $m\le 3n/2$ edges and exponent $b>0$. Use an auxiliary complete graph on an even number $N\ge2$ of vertices. Fix a graph $H$ on these vertices. For every edge $e$ of $\Gamma_n$ choose a set $B_e$ of auxiliary vertices called markers. The sets may overlap and may be empty. Put $B=\max(1,\max_e |B_e|)$. A vertex is exposed by a matching if no edge of the matching meets it.

Suppose both conditions hold.

1. For every perfect matching $M$ of $\Gamma_n$ there is a partial matching $P_M$ in $H$ covering every vertex of every $B_e$ with $e\notin M$. The edges of $M$ need not have all their markers exposed.
2. For each odd vertex set $U$ of $\Gamma_n$, let $D=\delta_{\Gamma_n}(U)$. Every matching in $H$ exposes some vertex of $B_D=\bigcup_{e\in D} B_e$.

The second condition is necessary for a particular kind of binary test. Suppose no edge of $H$ is charged, every charged edge has an endpoint in $B_D$, and every genuine perfect matching of the auxiliary complete graph pays strictly more than zero. If an $H$-matching covered $B_D$, pair its remaining vertices arbitrarily. This would give a free perfect matching. Conversely, charging **all** edges outside $H$ incident to $B_D$ suffices under condition 2. The $H$-edges in any free perfect matching would have to cover $B_D$.

Under conditions 1 and 2 we have
$$
  B\bigl(N^2+N+m+1\bigr)\ \ge\ 2^{bn}.
$$
In particular $N$ must grow exponentially in $n$ since $B\le N$. This obstruction already concerns matchings and prices. It assumes nothing about the size, coordinates, attainment or closedness of any candidate SDP.

The two conditions are consistent at exponential size. Make a clique with one vertex for each perfect matching of $\Gamma_n$, duplicating one vertex with the same label if necessary to make the order odd. Add an isolated vertex. Use these two components as $H$ and put a clique vertex in $B_e$ exactly when its label contains $e$. For $P_M$ leave a vertex labeled $M$ exposed and pair the rest of the clique. Every $B_D$ contains the entire clique, by oddness of the cut. Since the clique is odd, every $H$-matching misses a vertex there. The number of labels is at most $2^m$, and the hard graph has a perfect matching since otherwise its slack matrix would have no columns and could not have the stated positive exponential rank lower bound.

## A small LP for the exposed vertices of maximum matchings

Write $d=N-2\nu(H)$ for the number of exposed vertices in a maximum-cardinality matching. We give the details of the matching argument to specify exactly which exposed sets the LP represents.

**A tight separator.** There exists a vertex set $S$ such that the number $q$ of odd components of $H-S$ equals $|S|+d$. For any $S$, each odd component needs either an exposed vertex or an edge to $S$, so $q\le |S|+d$. If $d=0$, take $S=\varnothing$.

Otherwise $d\ge2$. Add $d-2$ vertices adjacent to each other and all original vertices. The enlarged graph has even order and no perfect matching, since deleting these new vertices from one would expose at most $d-2$ old vertices. Add edges until the graph $G$ is maximal subject to having no perfect matching. Let $T$ consist of its universal vertices.

Every component of $G-T$ is a clique. Otherwise a shortest path between nonadjacent vertices in a component gives consecutive vertices $x,y,z$ with $xz$ missing. Since $y$ is not universal, some $yw$ is missing as well. These four vertices are distinct. Take perfect matchings of $G+xz$ and $G+yw$. Each uses the added edge. Their union, with multiplicities, consists of alternating even cycles. If the two added edges are on different cycles, on each cycle choose the matching avoiding its added edge, a contradiction. On the same cycle, deleting the added edges leaves two paths of even length, each joining one of $x,z$ to one of $y,w$. On each path leave either endpoint exposed and pair the others consecutively. Leave $y$ and the endpoint among $x,z$ on the other path exposed. Joining them by $xy$ or $yz$ again gives a perfect matching in $G$.

If at most $|T|$ of those cliques were odd, match each odd clique to a distinct vertex of $T$, pair the remaining vertices inside each clique, then pair the remaining even number of vertices of $T$. Hence the odd clique count is at least $|T|+2$ by parity. All added vertices belong to $T$. Put $S=T\cap V(H)$. On returning to $H-S$ we only split cliques, and each odd clique contributes at least one odd component. We obtain $q\ge |T|+2=|S|+d$, as required.

**The variables.** Equality in the counting argument forces every maximum matching to send each vertex of $S$ to a different odd component. Every unpaired odd component then has exactly one exposed vertex. All other vertices are covered, and the even components are matched internally. For each odd component $C$ define
$$
 T_C=\{v\in C:H[C\setminus\{v\}]\text{ has a perfect matching}\}.
$$
Whether $C$ sends a vertex to $S$ or exposes one, that vertex must belong to $T_C$. In particular $T_C$ is nonempty. No claim that all vertices of $C$ qualify is needed.

Use a nonnegative variable $a_{sC}$ when $s\in S$ has a neighbor in $T_C$, and a nonnegative variable $z_v$ for $v\in T_C$. Missing variables are zero. Impose
$$
 \sum_C a_{sC}=1\quad(s\in S),\qquad
 \sum_{s\in S} a_{sC}+\sum_{v\in T_C}z_v=1\quad(C\text{ odd}).
$$
This uses at most $N^2+N$ variables. Every maximum matching gives a zero-one solution whose $z$ records its exposed vertices. Conversely, at an integral solution realize each chosen $a_{sC}$ using any neighbor in $T_C$, or expose the chosen $z_v$ in an unpaired component. Pair the rest internally using the definition of $T_C$ and the internal perfect matchings of the even components. Exactly $q-|S|=d$ vertices are exposed.

**Integrality.** Draw the fractional variables as edges between $S$ and the odd components, with each fractional $z_v$ drawn to a separate leaf on the $S$ side. At each constrained node with a fractional edge there are at least two such edges, since the sum is one. A nonempty fractional graph therefore contains an even cycle or a path between two unconstrained leaves. Alternately add and subtract a small amount along the cycle or path. Both directions preserve feasibility, so the point was not extreme. The polytope is bounded, giving precisely the convex hull of maximum-matching exposure vectors after projection.

## Applying the source theorem

A partial matching can be augmented to a maximum one without exposing any previously covered vertex. In its symmetric difference with a larger matching some path has one more edge from the larger matching. Flipping along this path covers both endpoints and preserves coverage of all internal vertices. Iterate. Thus the matchings in condition 1 can all be taken maximum.

Add one nonnegative variable $s_e$ per edge of $\Gamma_n$. Project to
$$
 y_e=B^{-1}\sum_{v\in B_e}z_v+s_e
$$
and set all other coordinates, including diagonal pairs, to zero. For every $M$, choose the augmented matching from condition 1. The first term is zero off $M$ and at most one on $M$. Nonnegative $s_e$ therefore give exactly $\mathbf 1_M$. Conversely condition 2 gives $\sum_{e\in D}\sum_{v\in B_e}z_v\ge1$ at every integral solution of the exposure LP, hence throughout it. Repeated markers can only increase this sum. Thus $y(\delta(U))\ge 1/B$ for every odd $U$.

This affine image of nonnegative solutions to linear equations has a diagonal SDP of order at most $N^2+N+m$ in the [source convention][def]. Apply Theorem 5.3(b) with $\varepsilon=1-1/B$. Its graph and exponent are fixed before the shift is chosen. The order is at least $2^{bn}/B-1$, proving the displayed bound.

The argument requires one common $H$ and the two stated conditions. In particular, it does not rule out tests that charge edges between nonmarkers or use information about pairs of exposed vertices beyond the single-vertex covering condition.

## A stronger bound on the number of distinct markers

Even arbitrarily many additional unmarked vertices cannot make a small marker set work. Put $R=\bigcup_e B_e$ and $L=|R|$. Under the same two conditions,
$$
  B\bigl(2L^2+L+m+1\bigr)\ \ge\ 2^{bn}.
$$
Condition 2 applied to the empty matching and a singleton cut gives $L\ge1$, so $B\le L$. Hence $2^{bn}\le (m+4)L^3$ and $L$ grows exponentially in $n$. So does the size of the largest individual marker set, since $L\le mB$ and $m\le 3n/2$. The number exposed at the same time can stay small. In the clique example a maximum matching exposes just two vertices.

Use the tight separator $S$ above and form the bipartite graph with sides $S$ and the odd components. Its edges are the allowed pairs $sC$ with a neighbor of $s$ in $T_C$. A matching saturating $S$ exists, since every maximum matching of $H$ gives one. Keep only the components $C$ for which $T_C\subseteq R$. Write $h$ for their number. These $T_C$ are nonempty and disjoint, so $h\le L$. In each omitted component we can expose a nonmarker if the component is left unpaired.

**Truncate the neighbor lists.** At each retained component keep any $\min(h,\deg C)$ of its neighbors in $S$. Call the resulting edge set $E'$ and its endpoints on the $S$ side $S'$. Every subset of retained components that could be matched before truncation can still be matched. Start with a matching covering exactly that subset on the component side. Keep its assignments for components of degree less than $h$. Reassign the other components in the subset one by one. Each has $h$ choices and at most $h-1$ are already used.

**Use a partial assignment.** Introduce nonnegative variables $a_{sC}$ on $E'$, nonnegative slack variables $u_s$ for $s\in S'$ and nonnegative variables $z_v$ for $v\in T_C$ in retained components. Set all other $z_v$ to zero. Require
$$
 \sum_{C:sC\in E'} a_{sC}+u_s=1\quad(s\in S'),\qquad
 \sum_{s:sC\in E'} a_{sC}+\sum_{v\in T_C}z_v=1\quad(C\text{ retained}).
$$
There are at most $h^2$ edge variables, at most $h^2$ slacks since $|S'|\le |E'|$, and at most $L$ exposure variables. The same alternating perturbation proves integrality. Draw each $u_s$ to its own unconstrained leaf opposite $S'$, and each $z_v$ to its own unconstrained leaf on the $S'$ side. The graph remains bipartite. The variables lie in $[0,1]$ by the equations and nonnegativity.

**Check the two directions.** For condition 1 take the maximum matching of $H$ obtained by augmenting $P_M$. Restrict its bipartite matching to retained components and use the truncation argument to match exactly the same subset of those components. Keep the original exposed vertex in each unmatched retained component and fill the slacks. Every indicated marker was exposed in the maximum matching, so none belongs to $B_e$ for $e\notin M$.

Conversely, start with any integral solution of the smaller LP. View its partial assignment as a matching in the original bipartite graph, restoring all neighbors and omitted components. Augment to a matching saturating $S$. Such a matching has maximum size $|S|$, and every augmentation preserves coverage of every previously matched component even if its partner changes. Realize this larger matching in $H$ using a neighbor in $T_C$ for each assigned component and pairing the remaining vertices of that component internally. In each still unassigned retained component expose the vertex indicated by $z$. In each unassigned omitted component expose any vertex of $T_C\setminus R$. Pair all remaining vertices internally, including those in the even components. All of $S$ is covered. The exposed markers of this maximum matching form a **subset** of the markers indicated by $z$. This inclusion suffices for condition 2, since an actual exposure in $B_D$ gives a positive $z_v$ there.

Consequently the same projection $y_e=B^{-1}\sum_{v\in B_e}z_v+s_e$ contains every required incidence vector and obeys every shifted odd-cut inequality, first at integral assignments and then by convexity. The $m$ additional variables $s_e$ are nonnegative and unbounded, as before. The diagonal SDP has order at most $2h^2+L+m\le 2L^2+L+m$. Applying Theorem 5.3(b) with the same shift gives the strengthened bound.

[odd]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Statements.lean#L29-L38
[actual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Matching.lean#L51-L56
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Definitions.lean#L26-L41
