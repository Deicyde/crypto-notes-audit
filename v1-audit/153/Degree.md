# Note 153 · What happens when a path in the degree-three reduction breaks?

**Perfect matchability can be recovered on every subgraph, even if path edges are missing.** The surplus condition is more delicate. On every sufficiently large host in Lean we can cut one edge of each path so that every component balances, yet the recovered graph has no edges. This does not contradict [Theorem 1.1][main]. The [reduction used for the lower bound][splitproof] fixes the path edges to one.

## Recovering the matching problem

The [paper][paper] uses one port per incident edge. [Lean][split] uses one port per color in a union of $d+1$ permutations. Several colors may join the same original pair. Number the ports of a path from 0 to $d$. Link $j$ lies between ports $j$ and $j+1$. Each link has degree two. Each port has at most one external neighbor, even on the right because each color is a permutation. On the full host exactly the $d-1$ interior ports per path have degree three when $d\ge1$.

In a perfect matching all $d$ links must match internally, leaving exactly one port $c$ for an external edge. Once $c$ is specified the internal matching is forced from the two ends. Link $j$ uses port $j$ for $j<c$ and port $j+1$ otherwise. This also proves sufficiency if those edges are present. Each missing edge to port $j$ requires $c\le j$, and each missing edge to port $j+1$ requires $c>j$. Thus the eligible ports form an interval, possibly empty.

Retain an external edge if present and eligible at both ends. Form the compact graph on the original vertices by joining pairs with at least one retained color. Its perfect matchings lift by independently choosing a retained color at each pair and filling the paths as above. Conversely every perfect matching on the split graph arises exactly once this way. In fact, the **number** of split perfect matchings is the permanent of the matrix of retained color counts. The proof also works with the paper's varying path lengths.

## Which surplus implication is valid?

[Surplus][promise] means that some union of components has one extra right vertex. If an interval is empty, the compact graph has an isolated vertex. Either that vertex or its complement witnesses surplus. Otherwise, within each path the internal matching above covers everything except one port. Its component has imbalance one toward the original side. All other fragments balance. All eligible ports lie in that one component, since the imbalance of each fragment is fixed independently of the matching.

A union of components of the split graph therefore has exactly the imbalance of the original vertices whose exceptional fragments it contains. Those vertices are closed under compact edges, since each retained edge joins two exceptional fragments. **A split surplus always gives a compact surplus.** Also, if the split input itself is a perfect matching, its compact graph is exactly a perfect matching. This gives a reduction in the reverse direction for the separation task, too.

The converse implication for surplus fails. Keep all external edges. On each old left path remove the edge between port 0 and link 0. On each old right path remove the edge between port $d$ and link $d-1$. For $d\ge2$ the sole eligible colors on the two sides are 0 and $d$. The compact graph is empty.

In the split graph each path has an isolated end port before adding external edges, plus one balanced fragment. Color 1 matches the left balanced fragments with the right balanced fragments. Color 0 attaches exactly one left end port to each right fragment, and color $d$ attaches one right end port to each left fragment. Thus every component balances. Extra colors between balanced fragments preserve that fact. This example works for the [actual permutations][blueprint], whose color set includes at least three choices. With one old vertex per side and three copies of the same permutation it gives a connected ten-vertex graph with nine edges and no perfect matching.

## Why the lower bound survives

* With all paths intact and colors of each pair tied to the original edge bit, the compact graph is the original input. Every split component is a union of entire paths, so surplus goes both ways. A positive input can acquire extra edges, but it contains a perfect matching. The [formal proof][hardness] uses monotonicity here. [Projection][project] costs no gates.
* Conversely, for $h$ old vertices per side, a compact circuit can solve the split problem with at most $(8d+4)h$ additional gates before padding. In the [unbounded fan-in model][gates], use $(5d+1)h$ input gates, $2(d+1)h$ ANDs for port eligibility and $(d+1)h$ ANDs to filter external edges. Replace each old input gate by an OR over the retained colors for its pair, empty when necessary. This works for matching or separation on **all** split inputs. The example only forces rejection of an input outside the separation promise.
* [Numbering][number] adds independent pairs. In the lower bound these edges are fixed to one. In the reverse circuit AND their inputs with the result. Write $K$ for the fixed number of [vertex kinds][size]. When $n\ge K$, the chosen torus side $q$ satisfies $Kq^2\le n<K(q+1)^2\le4Kq^2$. Thus the [loss in the exponent][lower] is bounded at every sufficiently large $n$. The [clique proof][clique] can invoke the resulting degree-three bound at every sufficiently large required side length.

Run `python3 -I -B degree.py | diff -u degree.log -` for the [checker](degree.py) and [output](degree.log). It exhausts 18,496 subgraphs across six small hosts and checks 14,000 further seeded samples. It directly counts matchings, compares with the permanent and computes all subset sums of component imbalances. Of 2,048 inputs on the ten-vertex host, nine violate the surplus converse, four of them connected. The log gives input count, violations, connected violations and minimum edge count among violations. The general claims are written proofs. The checker does not compile Lean.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/intro.tex#L5-L10
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/matching.tex#L204-L218
[splitproof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/DegreeThree.lean#L72-L99
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/DegreeThree.lean#L14-L47
[promise]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Definitions.lean#L105-L111
[blueprint]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Explicit.lean#L35-L49
[hardness]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Hardness.lean#L16-L34
[project]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Circuits/Projection.lean#L56-L67
[gates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Definitions.lean#L18-L37
[number]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Numbering.lean#L14-L45
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Explicit.lean#L63-L85
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/LowerBound.lean#L22-L61
[clique]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/Clique.lean#L108-L120
