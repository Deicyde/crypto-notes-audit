# Note 170 · Splitting each grid crossing forces degree two

Take an odd prime $p$ and a board with $m\ge n\ge5$, $p\mid m-n$ and $m-n$ odd. Fix $N\ge m$. Give an $N\times N$ grid any parity charges of odd total. Now form a second graph by replacing each grid vertex by two vertices joined by a short edge, attaching west and north to one end, east and south to the other. Give this graph any odd-total charges too.

| Graph | Minimum interpretation degree on this board |
|---|---:|
| Ordinary grid | 1 |
| Split grid | 2 |

Both graphs are simple, connected and planar. Both contain the $N\times N$ grid as a minor. They meet the graph hypotheses of [the parity version of Theorem 12.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Statements.lean#L65-L71). This is a separation for the paper’s [board interpretations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/Ranks.lean#L40-L72). It gives no separation in Frege proof sizes. [The degree-two upper bound](Locality.md) applies to both graphs. The lower bound here rules out **every** degree-one substitution on the split grid.

The comparison applies along the actual sequence of boards. For $q=2$ the [formal proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/OtherModuli.lean#L23-L46) takes $n=\lfloor N/2\rfloor$ and the largest $s$ with $(14(p+2)^s)^6\le n$. For large $N$, $s\ge1$ and the [odd residue](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/OtherModuli.lean#L77-L85) forces $a=1$ among $1,2$. Thus $m=n+p^s\le N$.

## Why degree one works on the ordinary grid

Use the [one-bit parity clauses](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Tseitin.lean#L13-L23). They forbid every incident bit pattern of the wrong parity. Orient edges right and down. Route cell $(i,j)$ from the left end of row $i$ to column $j$, then down to its bottom end. Take the first $m$ rows and first $n$ columns. A route of length zero is allowed. Let $b_z$ be the number of sources minus the number of sinks at $z$. Its reduction modulo two has odd total.

Set each edge bit to the sum of the indicators of the cells whose paths use it. These cells all share a row or all share a column, so the sum is Boolean on every partial matching. At $z$, the signed outflow minus $b_z$ is in $I_1$ because only an unmatched source or sink contributes a discrepancy. Every wrong-parity incident pattern has signed outflow differing from $b_z$ by exactly $1$ in absolute value. In the interior the difference lies between $-2$ and $2$. A source alone has at most one incoming edge, a sink alone at most one outgoing edge, and the same interval works on the boundary.

Subtract the forbidden pattern’s signed outflow. Each bit difference is, up to sign, the indicator of the corresponding literal of its forbidding clause. This yields the required identity with constant multipliers. Any other odd-total charge is obtained by flipping a fixed set of edge bits, since the even set of vertices needing a change can be paired and joined by paths. This just permutes the forbidden patterns and literal signs. Degree zero is impossible because it gives constant assignments and $I_0=0$.

## A necessary condition on planar graphs

**Claim.** On any simple planar graph of maximum degree four, a degree-one interpretation of an odd-total parity formula on this board requires at least $n^2/54$ vertices of degree four. The split grid has none. The [pair counting argument](Cover.md) gives $\lfloor(n-1)^2/4\rfloor$. [Tracking crossing parity](Crossings.md) gives $(4/9-o(1))n^2$ along the paper’s sequence.

### 1. What an affine Boolean assignment can see

Write $A_u$ for the star of a board vertex $u$, the set of cells on its row or column. A Boolean function in $B_1$ is constant or, up to complement, the indicator of hitting a subset of one star. Indeed, complement to make the value at the empty matching zero. Evaluation on singletons makes all linear coefficients zero or one. Two disjoint cells with coefficient one would give $2$ on that matching, impossible for odd $p$. Pairwise intersecting cells share a row or a column.

Choose such a center for each nonconstant graph edge. At a graph vertex $z$ let $W_z$ be the at most four chosen centers of its incident edges. **Every matching covering $W_z$ must give the right parity at $z$.** Keep just the matched pairs touching $W_z$. At most four pairs are frozen, and all incident edge values are fixed under extensions. On the remaining $M\times L$ board both sides are nonempty and $M\equiv L\pmod p$. Give weight $1$ to each singleton in the first row or first column except their intersection, which gets $2-M$. Give the empty matching weight $1-M$ and all others zero. In $\mathbb F_p$ these weights sum to one, and every row and column has total incident weight one. After adjoining the frozen pairs the weighted sum kills every $u_v$, hence all of $I_1$. If a clause at $z$ failed, each of its literal multiples would vanish on this entire support. Applying the weighted sum to the clause identity would give $1=0$.

### 2. How local constraints fit together

For each graph edge $e$, use a label $S_e$ contained in its center’s star, and a bit $c_e$, so that the edge bit on covered views is

$$
c_e+|S_e\cap\mu|\pmod2.
$$

A constant uses the empty label. Complement $S_e$ within its star and flip $c_e$ if necessary to make the label at most half the star. This normalization is used only where the center is covered and is made once per edge.

The rest of the argument uses parity. Set $D_z=\bigtriangleup_{e\ni z} S_e$ and $d_z=\mathrm{charge}(z)+\sum_{e\ni z}c_e$. On all matchings covering $W_z$, the parity of $|D_z\cap\mu|$ is $d_z$. Consequently there are bits $a_{zu}$, zero outside $W_z$, with

$$
D_z=\mathop{\triangle}_{u:a_{zu}=1} A_u,\qquad
d_z=\sum_u a_{zu}\pmod2. \tag{1}
$$

To see this, match the selected rows and columns to distinct partners outside $W_z$. There is a spare partner on each side since $m,n>|W_z|$. Varying one partner while fixing the others shows that membership in $D_z$ is constant along the external cells of each selected star, say $a_{zu}$. For a cell between two selected vertices, replace their two external pairs by their common cell. Membership there must be the sum of the two bits. Outside the union of the stars it is zero. This proves (1).

Summing (1) over $z$ cancels each edge label twice. Checking each cell shows that the totals $\sum_z a_{zu}$ are equal modulo two for all board vertices. The total of the $d_z$ is odd, so **every one of those totals is odd**.

At a graph vertex of degree at most three the incident labels cannot contain two disjoint cells in their union. If $D_z$ is empty, each cell present occurs at least twice, and two disjoint cells would need four labels. Otherwise an active center with $a_{zu}=1$ has more than half its star external, since at most two opposite centers were chosen and the star has size at least five. Covering those external cells requires at least two labels centered there. Thus only one center is active. A cell outside its star would have to occur twice in the at most one remaining label.

### 3. Every three rows and three columns require a crossing

Select any three rows and three columns. For each of the nine cells $ij$ form the plane edge set $C_{ij}$ of graph edges whose labels contain that cell. Regard an edge set as a chain modulo two, with boundary the vertices of odd degree. By (1) its boundary is the symmetric difference of the odd sets $B_i,B_j$, where $B_u=\{z:a_{zu}=1\}$.

Suppose no vertex sees two disjoint selected cells. At every vertex the selected labels together then lie in one star of the $3\times3$ board. Its restricted $D_z$ is either empty or that whole star. Indeed (1) expresses it as a sum of stars, and a sum supported on a single star has those two possibilities by checking the other two rows or columns. The only dependence of the six stars is their total sum, as checking each cell shows. Since at most four coefficients in (1) are nonzero, the selected coefficients must be all zero or the single indicated center. In particular the six $B_u$ are disjoint and each avoids all nonincident chains. Chains of independent cells are disjoint as well.

This is impossible in the plane. Place six new points in convex position, rows first and columns second. For each center $u$ join the points of $B_u$ to its new point by generic polygonal arcs. Add that collection modulo two to all three incident chains. Their new boundary at this end is precisely the new point because $|B_u|$ is odd. The total parity of crossings over unordered pairs of independent chains stays unchanged. Each nonincident chain is independent of exactly two of the three changed chains, so every added crossing is counted twice. The disjointness just established lets us use transverse intersections away from endpoints.

Now replace each chain in turn by the straight chord between its new endpoints. The difference is a closed chain and the four chains independent of this one also sum to a closed chain, the complementary four-cycle. Two closed polygonal chains cross evenly in the plane, as follows by decomposing them into simple cycles and counting entries and exits. So the total parity is still unchanged. Initially it was zero. In the convex drawing each choice of two rows and two columns gives exactly one crossing, hence nine in all. This contradiction proves the assertion.

Finally, select the three rows and three columns uniformly and independently. A vertex witnessing two disjoint cells must have degree four and at least two of its at most four original centers selected. For each specified pair the probability is at most $9/n^2$, using $9/(mn)$ on opposite sides and $6/(n(n-1))$ or less on the same side. The union bound gives at most $54/n^2$ per vertex. Every choice needs a witness, proving the claim.

## Checks and scope

[Run the exact checks](check.py) with `python3 -B check.py` and compare [the log](check.log). They compute parity ranks on every set of up to four centers on two small boards, check all 708,561 normalized triples on a five-by-five board, test both routing constructions on all 19,081 matchings of an eight-by-five board, and check the crossing parity in every convex order. These finite tests are independent of the written proof. The small grids illustrate the mechanism. The last arithmetic check separately verifies a board meeting the paper’s size cutoff. Only the upper bound via locality is machine-checked in Lean.
