# Note 195 · The same pair works in every positive characteristic

**There are two sequences of simple, bipartite, 3-vertex-connected cubic graphs with the following properties.**

* At stage $k$ the two graphs have equal order and exactly the same counts of each rooted induced ball of every radius up to $k$, even with the two vertex colors retained.
* Both sequences converge locally to the same limit.
* For every field of positive characteristic, the normalized ranks of the two ordinary unweighted adjacency matrices converge to **different** limits.

In particular, interleaving the sequences gives a single locally convergent sequence for which normalized rank fails to converge in **every** positive characteristic. There is more freedom. **For each prime there is a nondegenerate closed interval, and all rank limits in the product of these intervals can be chosen independently** while keeping the same local data. Convergence itself can be chosen separately in each characteristic. This strengthens the [source graph consequences](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/consequences.tex#L13-L23). The proof uses [the cubic construction](Cubic.md) and a separate mixing argument. It makes no claim that the mixed sequences remain towers.

## 1. A finite example over every field

The [first check](cubic.py) uses four sheets numbered modulo four. Take two generators acting by shifts $1$ and $a$ for $a=1$ or $2$, and one equation $x_g+x_{g+a}=0$ per sheet. The first action keeps the sheet system connected. The second permutation has one even cycle for $a=1$ and two even cycles for $a=2$. Each even cycle gives exactly one free value in any characteristic. Thus the two nullities are one and two.

The conversion uses seven triples per sheet. The resulting graphs each have $42\cdot7\cdot4=1176$ vertices. By [the rank calculation](Cubic.md), their adjacency ranks are 838 and 836 outside characteristic three, and 836 and 834 in characteristic three. The [second check](splice.py) matches the complete histograms of rooted colored balls through radius five. This is a finite example. For increasing radii it is essential to keep the gap proportional to graph order, which is where the upstream matrix theorem enters. [The first checker](cubic.py) also adds a repeated-term constraint targeting each of 2, 3 and 5 separately. The rank difference then appears only in the selected characteristic, as explained in Section 3.

## 2. A splice with bounded rank cost

In two disjoint 3-vertex-connected cubic bipartite graphs remove one vertex from each, of opposite colors, and match their three exposed neighbors by three edges. The result is again simple, bipartite and cubic. It remains connected after deleting any two vertices.

Indeed, if each side suffers at most one further deletion, each side remains connected by 3-connectivity and some matching edge survives. If two deletions lie on one side, the other side stays connected. Every component on the damaged side contains a surviving neighbor of the removed vertex, since before the splice the two additional deletions alone could not disconnect it from that vertex. Thus all components join the intact side.

Removing a vertex deletes one row and one column, changing rank by at most two. Inserting an undirected edge changes rank by at most two. Hence one splice changes rank from the sum by at most ten over any field and reduces the total order by two.

**Preserving exact ball counts.** We will splice a list of blocks into a path. For each join use a vertex of one color on the left and a vertex of the other color on the right. In each internal block keep its two chosen vertices at distance greater than $4k+4$. In the paired list require the same separation and match the colored rooted $(2k+2)$-balls about corresponding chosen vertices by isomorphisms. Transport every neighbor matching through these isomorphisms. Suppose corresponding unspliced blocks have equal radius-$k$ histograms.

Only roots within old distance $k$ of a removed vertex need attention. A root farther away cannot see a deleted vertex or traverse a new edge in $k$ steps. It also cannot see both ends of a new edge in its induced ball without such a traversal, since these ends are in different old blocks. The removed roots themselves are dropped in matching pairs. The other affected roots can be paired by the chosen ball isomorphisms. Every new walk of length at most $k$ from one of them stays in the union of the two matched neighborhoods of that splice. In the original block it reaches at most distance $2k+1$ from the chosen vertex, including after any returns by matching edges. On the other side it stays within $k+1$. No other splice is accessible there. The maps therefore identify their full induced balls, including all edges between boundary vertices. Subtracting the old counts in the affected neighborhoods and inserting the new ones preserves equality. Truncation gives equality at smaller radii.

The [finite splice check](splice.py) splices the same first graph onto each of the two graphs in Section 1. It checks the resulting two orders of 2,350, local histograms and adjacency ranks. These small graphs are a separate direct test. The general construction below chooses much larger neighborhoods around the splice sites.

## 3. Turn the difference on in just one characteristic

List the primes as $p_1,p_2,\ldots$. For each $i$ take the two equal-index chains of [Cubic.md](Cubic.md) designed for characteristic $p_i$. The matrix entries are represented by fixed integer lists of terms. **Before converting to triples**, append one equation to every original variable at every sheet,
$$
\underbrace{x+\cdots+x}_{p_i\ \text{terms}}=0 .
$$
This equation is kept as a list of $p_i$ separate slots, including when it evaluates to zero. The auxiliary-variable conversion, replication and equality constraints in [Cubic.md](Cubic.md) are valid over any field for this fixed list. The underlying graphs need no edge weights.

In characteristic $p_i$ the new equations impose nothing. In every other characteristic, including zero, they force every represented original value $x-z$ to vanish. The raw triple slots may still equal a nonzero common reference in characteristic three. Let $E_i$ be the positive number of triples per sheet after the addition of $2p_i-1$ triples per original variable, and $L_i\ge1$ the original positive normalized nullity limit over $\mathbb F_{p_i}$. Call the graph sequence from that chain $A_i$ and the one from the zero-limit chain $B_i$. At finite index $n$ their normalized adjacency ranks obey formula (1) of [Cubic.md](Cubic.md), with the one-dimensional reference correction only in characteristic three. Their limits in characteristic $p_j$ are consequently
$$
\rho_{p_j}(A_i)\longrightarrow
\begin{cases}
5/7-g_i & j=i,\\
5/7 & j\ne i,
\end{cases}
\qquad
\rho_{p_j}(B_i)\longrightarrow 5/7,\qquad
g_i=\frac{L_i}{21E_i}>0 .
$$
Over characteristic zero both limits are $5/7$. No cross-characteristic convergence assumption or choice of signs is needed. Each pair has a common local limit and identical local counts through every fixed radius once sufficiently far out in its two towers. The local limit can depend on $i$.

## 4. Realize the mixtures by finite connected graphs

At stage $k\ge1$ take one sufficiently late block from each side of each pair for $i\le k$. Require its normalized ranks in the first $k$ characteristics to be within $1/k$ of their limits. Require the colored balls at every vertex through radius $2k+2$ to have stabilized to those of the block's infinite graph, as in [Section 5 of the construction](Cubic.md). Write $n_i$ for the common order within pair $i$ at this stage. Take $n_i\ge k+4$ and large enough to select widely separated splice sites.

Specifically, each vertex type in a finite template has a number of lifts tending to infinity on both sides. For each color choose a fixed type of that color. In each block choose one vertex of the first type and one of the second, with distance greater than $4k+4$. This is possible because degrees are bounded while the number of lifts grows. Corresponding chosen vertices have isomorphic neighborhoods by stabilization.

Assign weights $w_i=2^{-i}$, so $\sum_i w_i=1$. Choose positive integer multiplicities $m_i$ so the fractions
$$
\frac{m_i n_i}{D},\qquad D=\sum_{r\le k}m_r n_r,
$$
differ in total absolute error by at most $1/k$ from $w_i/\sum_{r\le k}w_r$, and $\sum_{i\le k}n_i/D\le1/k$. Rounding $T w_i/n_i$ up for a sufficiently large common $T$ does both.

These choices are independent of the desired ranks. For any numbers $\theta_{k,i}\in[0,1]$ take $\lfloor\theta_{k,i}m_i\rfloor$ copies from $A_i$ and the other copies from $B_i$. Use the same ordered list of block indices and the same multiplicities for all choices. Splice the list into a path as in Section 2, transporting all matching choices from the all-$B$ list. The orders agree and all radius-$k$ counts agree exactly, regardless of the choices. Each final graph $G_k$ has the claimed degree, bipartition and connectivity.

Let $C=\sum_{i\le k}m_i$. Then $C/D\le 1/(k+4)$. Splicing changes order by $2(C-1)$ and rank by at most $10(C-1)$. At fixed radius $r$ it changes at most $O_r(C)$ rooted balls by the degree bound. Thus all these changes vanish after normalization in the limit. Before splicing, the normalized ranks and the ball frequencies are exactly the size-weighted averages. The common local limit is the $w_i$-weighted mixture of the block limits, by the rounding bound, stabilization for each fixed block and the summable tails.

For every fixed $j$, only block $j$ can change the limiting rank in characteristic $p_j$. Rounding the copy counts costs at most $\sum_{i\le k}n_i/D$, which tends to zero. Consequently
$$
\boxed{\rho_{p_j}(G_k)=5/7-2^{-j}g_j\theta_{k,j}+o(1)\qquad(k\to\infty).}
$$
The error tends to zero independently of the chosen parameters for that coordinate. Rank is unchanged on extending the prime field, by the nonzero-minor criterion.

Choosing the two endpoint lists, all zeros and all ones, proves the announced pair. Holding each coordinate constant in $k$ realizes the whole product $\prod_j[5/7-2^{-j}g_j,5/7]$. Alternating between zero and one for any chosen subset of primes, with the other coordinates held constant, gives nonconvergence exactly on that subset of the positive characteristics. These are existence statements. They require no algorithm for calculating the positive limits $L_i$.

## 5. The entire set of subsequential limits

List primes in increasing order. The approximation in Section 4 is even uniform in $j$. For $j\le k$ all the estimates used there are uniform by the simultaneous $1/k$ requirement and the common rounding and splice bounds. For $j>k\ge2$ every block has pre-splice normalized rank exactly $5/7$ in characteristic $p_j$, since no target prime is $p_j$ and $p_j\ne3$. The missing target correction is at most $2^{-j}$ because $g_j\le1$.

The product of intervals in Section 4 is compact in the supremum metric. It is closed in the complete space of bounded sequences, and finite grids in the first few coordinates give arbitrarily fine finite nets because all later interval widths tend uniformly to zero. Given any nonempty closed subset of that product, concatenate finite $1/r$-nets chosen within the subset for $r=1,2,\ldots$. Use these vectors as successive targets, inverting the affine maps of Section 4 for their coordinates. The target sequence has exactly the prescribed subset as its set of subsequential limits. Uniformly vanishing errors give the same assertion for the **actual rank vectors**. The orders and the local counts through radius $k$ at stage $k$ are still unchanged.

## Checks and scope

Run **python3 -B splice.py** with [cubic.py](cubic.py) in the same directory and compare [splice.log](splice.log). The checker uses a depth-first search after deletion of each vertex, requiring the remainder to be connected and to have no articulation vertex. It enumerates rooted induced balls and records the complete adjacency lists and colors under an explicit breadth-first ordering. Matching these encodings gives actual rooted isomorphisms. It also computes full adjacency ranks in characteristics 2, 3, 5, 7 and 11. The general proofs, including the countably many field limits and the connectivity argument, are written mathematics.
