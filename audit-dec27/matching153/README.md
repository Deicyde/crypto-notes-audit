# Note 153 · How many input bits actually matter?

**Theorem 1.1 survives.** The [paper][intro] and the [Lean statements][main] require exponentially many monotone gates at [every sufficiently large side length][quantifier]. This holds even for a single logspace-computable family of graphs of maximum degree three.

There is a measurable difference in the application. [Corollary 5.2][paper] uses one bit per edge. The [formal all-length function][statement] explicitly allows unused bits. In the [concrete Lean construction][witness] **at least one bit in six is unused** at every sufficiently large length. We compute the exact number and prove every remaining bit matters even under the weaker separation promise.

The difference costs no exponential lower bound. The original graph gives the paper’s conclusion at its actual edge count. A further construction below gives **exactly $N$ relevant variables at every sufficiently large $N$**, on a connected graph, with no edge forced in every perfect matching. This refinement goes beyond the claim in the paper.

## From the main theorem to the edge variables

[Theorem 4.1(a)][separator] asks for acceptance of perfect matchings and rejection whenever a union of components has one extra right vertex. [Lean’s definition][defs] expresses closure directly by requiring the two endpoints of each present edge to agree on membership. This includes isolated vertices. [The proof][proof] chooses the graph before the circuit and proves this stronger separation lower bound with [degree at most three][degree]. The same graph and exponent then work for both parts of Theorem 1.1.

[Lean][within] permits a circuit to name any of the $n^2$ pairs but only tests subgraphs of the host. A circuit using only host edges already qualifies. Conversely the outside variables can be replaced by false with [no change to the gate count][project]. The input convention makes no difference here.

In the [actual implementation][slots], for $n=\lfloor N/3\rfloor$, each left vertex receives three bit positions. An edge uses the position given by its rank among that vertex’s neighbors. [The span program][spread] fills the remaining positions with zero vectors. Bijective labels alone do not imply that every input matters.

## Counting the exact number of essential inputs

Write $d$ for `B.Δ`, so there are $d+1$ colors, and $t$ for the size of `B.T`. These are fixed independently of $n$. In the [particular blueprint][blueprint] we have $d\ge1$. Put

$$
K=(2d+1)t,\qquad H=(5d+1)t,\qquad q=\left\lfloor\sqrt{n/K}\right\rfloor .
$$

Consider $n\ge K$. Before [splitting][split], each side has $tq^2$ vertices. Each old vertex becomes a path with $d+1$ ports on its own side and $d$ links on the opposite side. For each old left vertex there are $d+1$ external edges and, counting both old sides, $4d$ path edges. Even coincident permutations give distinct edges because the ports retain the color. [Ports.lean](Ports.lean) verifies a unique encoding of these edges. The [numbered graph][graph] therefore has $Kq^2$ core vertices per side and $Hq^2$ core edges. [Numbering][numbered] adds $n-Kq^2$ disjoint edges.

The actual edge count $E(n)$ and the number $U(N)$ of unused positions satisfy

$$
E(n)=n+3dtq^2,\qquad
U(N)=N-E(n)=(N\bmod 3)+2(n-Kq^2)+(d+2)tq^2.
$$

Since $2H+3t=5K$, we have $2E(n)\le5n$ and $U(N)\ge\lceil N/6\rceil$. At $n=K(q+1)^2$ the edge count jumps by $1+3dt(2q+1)$. Thus simply deleting unused positions leaves arbitrarily long gaps in the sequence of lengths. [Lengths.lean](Lengths.lean) checks the bounds and the jump.

**Every actual edge is essential.** Fix a color $c$ and use its permutation on all ports of that color. Inside every old vertex match link $j$ to port $j$ for $j<c$ and to port $j+1$ otherwise. The inverse permutation gives an inverse to this pairing. Each external edge occurs for its own color and is absent for another. Colors $0$ and $d$ realize opposite choices at every link. Append all the disjoint edges to get a perfect matching of the full host.

For any edge $e$, choose such a matching $M$ containing it. Every separator accepts $M$. Deleting only $e$ isolates its right endpoint, giving a negative input with surplus one. Thus the number of essential variables is exactly $E(n)$. For the [span question over any field][span], $E(n)$ is also the minimum number of labeled vectors, since every essential variable needs a label and the edge vectors suffice.

For the original corollary, enumerate actual edges in row order. Given $n$ and the compact input, a logspace machine can count earlier edges by [recomputing adjacency][adj] and simulate the [component test][log] by rescanning the input. The lower bound transfers by renaming, with $E(n)\le3n$. This recovers the paper’s input convention on the original family.

## A connected graph with exactly N genuine edge bits

For every sufficiently large $N$ choose the largest $q$ with $Hq^2\le N-5$. Take the original graph at side length $m=Kq^2$, so it has no disjoint padding. [Lengths.lean](Lengths.lean) proves $N<12m$ and $5\le r=N-Hq^2<H(2q+1)+5$. Only $O(\sqrt N)$ extra edges are needed.

This core is connected. In the [blueprint][blueprint], the stay move with all shuffles connects all copies at any torus point. The [two horizontal shears][shears] with parameters 1 and 0, composing the first with the inverse of the second, translate the horizontal coordinate by one. The vertical shears do the same vertically. Insert three inverse pairs to make [words of length eight][walk]. These moves connect the whole torus, and splitting vertices into connected paths preserves connectivity.

Choose the first edge $uv$ in row order. Replace it by the path $0,1,\ldots,2l+1$ from $u$ to $v$, where $l=\lfloor r/2\rfloor\ge2$. If $r$ is odd add the chord $1$–$4$. This adds exactly $r$ edges and keeps the graph connected, bipartite and of maximum degree three.

* A matching using $uv$ extends by pairing $0$–$1$, $2$–$3$, and so on. A matching omitting it extends by pairing $1$–$2$, $3$–$4$, and so on internally. Together these extensions use and avoid every path edge. To use the chord, replace the first two internal pairs by $1$–$4$ and $2$–$3$. The old edges retain both choices. Deleting an edge from a matching again certifies its relevance.
* To transfer hardness, let only $0$–$1$ read the old edge bit. Set every other new edge to one. The image of a perfect matching **contains** a perfect matching, which suffices by monotonicity as in [Lean’s reduction][reduce]. For a surplus witness, assign all internal vertices the membership of $v$. This preserves closure and adds equally many vertices on the two sides. A monotone separator on the new host thus yields a separator of the same size on the original core. Thus its size is at least $2^{cm}\ge2^{cN/12}$ for all sufficiently large $N$.
* The new graph is computable from $N$ in logarithmic space by integer counting, repeated adjacency queries and the explicit path rule. In compact edge order its span test still uses logarithmic space and has minimum span-program size exactly $N$ over every field.

## Verification boundary

Run `sh replay.sh` with Lean 4.34.1 via elan and Python 3. The [axiom log](expected.log) covers 18 checks. [Ports.lean](Ports.lean) proves the pairing and sensitivity claims for an arbitrary family of permutations using the isolated-vertex part of the promise. [Lengths.lean](Lengths.lean) proves the universal integer identities. [Path.lean](Path.lean) checks the three local matchings and the cut assignment. These independent Std proofs use transcribed definitions. The full graph assembly, connectivity, logspace simulation and use of the upstream lower bound are mathematical arguments above. The runner does not rebuild the Mathlib project.

[Exhaustive small tests](check.py) cover 36,864 projected subgraphs, including duplicate permutations, with and without a chord. They compare perfect matching and the entire multiset of component imbalances. The [test log](check.log) concerns small examples outside the asymptotic bound. The [previous review](../../v1-audit/153/README.md) concerns a separate choice of labels inside the lifting argument.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/intro.tex#L5-L16
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Statements.lean#L18-L30
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/consequences.tex#L18-L32
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Statements.lean#L42-L55
[separator]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/matching.tex#L2-L12
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Definitions.lean#L105-L111
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/LowerBound.lean#L20-L61
[project]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Circuits/Projection.lean#L56-L67
[slots]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/ExplicitFunction.lean#L19-L43
[spread]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/ExplicitFunction.lean#L54-L102
[blueprint]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Explicit.lean#L19-L56
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/DegreeThree.lean#L16-L44
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Explicit.lean#L61-L101
[numbered]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Numbering.lean#L14-L45
[span]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/SimplerQuestions.lean#L14-L27
[adj]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/InLogSpace.lean#L19-L46
[log]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/SpanInLogSpace.lean#L45-L77
[shears]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs/Margulis.lean#L19-L42
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Expander.lean#L17-L39
[reduce]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Hardness.lean#L24-L34
[witness]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/ExplicitFunction.lean#L117-L153
[within]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Definitions.lean#L51-L55
[quantifier]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Definitions.lean#L63-L65
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/matching.tex#L204-L218
