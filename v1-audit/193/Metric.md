# Note 193 · Does the metric in Lean give the promised geometry?

**Yes.** Two points require care in [Theorem 1.2][paper]. A distance can agree on every face and every sufficiently small ball but fail to be a length metric. Also, all three types of vertex link attain the curvature threshold exactly. We checked both on the paper's complex, including the passage from finite covering spaces to simplicial covers.

## Is the supremum the intrinsic distance?

[The metric][realization] takes the supremum of $f(y)-f(x)$ over real functions satisfying the [distance bound on each face][short]. Let $D(x,y)$ be the infimum of the costs of finite chains of points from $x$ to $y$, where a step lies in a single face and costs its hyperbolic length. These chains exist by connectedness. Every permitted function telescopes to at most the cost of each chain. Conversely $f(z)=D(x,z)$ is permitted, by appending one step, and attains $D(x,y)$. [Chains.lean](Chains.lean) proves this equality without assuming the infimum is attained.

Here it is attained. Folding all faces to the model triangle cannot increase the length of any chain. If a chain visits one face twice, shortcut the intervening steps in that face. This leaves at most one segment per face. There are finitely many possible face lists and for each feasible list the intermediate joints range over a compact product of closed intersections. Minimize the continuous sum of distances. The minimizing segments concatenate to a geodesic, since any shorter subarc would shorten the chain. [The formal proof][metric] also identifies the topology with the usual realization and proves the face distances are unchanged.

The distinction is measurable on this very complex. Across any edge opposite type 12, the [pages][pages] have $2^{16}$ different apexes of type 12, distinguished by [the coordinate fixed at the apex][vertices]. Write $L$ for the longer side of the [model triangle][model] and $h$ for the altitude from that apex. The two long sides are equal. The midpoint route between two apexes has length $2h$, and this is exact. On each face containing one apex $A$ put $f_A(x)=\max(0,h-d_{\rm face}(A,x))$, and put it zero elsewhere. This fits across boundaries, since the opposite side is at least $h$ away. No face contains two of the apexes. Thus $f_A-f_B$ is allowed and gives the matching lower bound. The right triangle at the midpoint has $\sinh h=\sin(\pi/3)\sinh L$, so $2h>L$.

Consequently $\min(d,L)$ would keep the topology, every individual face distance and all sufficiently small balls with their induced metrics, yet shorten these pairs. It preserves every path length by refinement of partitions, so it fails to be intrinsic. The actual supremum excludes this shortcut.

## Is equality in the link test dangerous?

The [paper's link argument][girth] excludes angular cycles below $2\pi$. We independently counted the cycles at equality **through each fixed link edge**. With $q=65536$, the counts are

| Vertex type | Shortest length | Number through each edge |
|---|---:|---:|
| 23 or 31 | 6 | $(q-1)^2(q-2)$ |
| 12 | 8 | $(q-1)^2((q-2)(q-3)+q-1)$ |

Start on the given edge and change first its $i$ coordinate, then its $k$ coordinate, alternately. Each unoriented cycle through the edge has exactly one such traversal. Translate the start to the identity. Write $y_1,\ldots,y_m=0$ for the successive partial sums of the $i$ increments, and $s_j$ for the conjugates of the $k$ increments. The $y_j$ are distinct from their cyclic neighbors and all $s_j$ are nonzero. [The group law][law] says the remaining closing conditions are

$$
\sum s_j=\sum y_j s_j=0,\qquad \sum y_j^2 s_j=0\quad\text{only required for type 12}.
$$

For two changes of each kind, or three at type 12, the Vandermonde matrix has full column rank. At the first possible length with all $y_j$ distinct there is a one-dimensional kernel with every nonzero vector supported everywhere. This gives $q-1$ choices after choosing the ordered distinct nonzero $y_1,\ldots,y_{m-1}$. For type 12 at $m=4$, exactly three distinct values would force a singleton's coefficient to vanish. Two distinct values must alternate, giving $q-1$ choices of the other value and $q-1$ choices for each pair of equal coefficients. The walks are embedded because a repeated vertex would give a shorter cycle.

Thus every edge realizes equality in the [link criterion][criterion]. The criterion permits equality. [Lean independently gives these girths][sharp] and obtains local comparison using [two successive comparisons][stewart]. The formal [marked triangles][definition] cover any pair of points on different sides by relabeling their common corner. On one side distances are exact. [A comparison exists even for a degenerate triangle][hinge], and using the center as observer keeps the dividing points inside the open ball. The comparison condition is substantive.

## Does every finite cover enter the bound?

The [conclusion][theorem] uses [simplicial covers][covers]. A finite-sheeted covering space lifts each closed simplex uniquely once a lift of one vertex is fixed. Restrictions agree on common faces through that lift. The [formal transfer][lift] identifies the resulting realization with the given space over the base. A nonempty space yields a nonempty vertex set. Lifts of an edge match its endpoint fibers bijectively, so the connected base has a common fiber size $s$, even when the cover is disconnected. Each base triangle has exactly $s$ lifts. Using all subsets as cochain inputs adds no restriction because edge values extend arbitrarily elsewhere. The strict inequality counts the same triangles with denominator $s\,2^{112}$. [The actual construction][main] uses one fixed cochain for all covers.

## Reproduction and limits

The [Lean log](Chains.log) covers chain duality. The application, minimizing paths, apex distances and cycle counts are written arguments. [The replay](links.py) constructs coset graphs in the subfields of sizes 4 and 16 and counts shortest alternate paths after deleting an edge, testing every edge at size 4 and one per type at size 16. For the full field it evaluates the formulas only. See [the output](links.log). We did not rebuild the upstream development or reprove the cochain lower bound in this check.

With Lean 4.34.1 and Mathlib on LEAN_PATH, run

~~~sh
lean -j1 -DautoImplicit=false Chains.lean
python3 -B links.py | diff -u links.log -
~~~

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/intro.tex#L25-L29
[realization]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Metric/Realization.lean#L109-L152
[short]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Metric/Gluing.lean#L16-L38
[metric]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Metric.lean#L95-L126
[pages]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Complex/Group.lean#L79-L103
[vertices]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Tests/Girths.lean#L32-L40
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Metric/Triangle.lean#L187-L222
[girth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/complex.tex#L75-L94
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/complex.tex#L4-L19
[criterion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/complex.tex#L96-L103
[sharp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Tests/Girths.lean#L93-L99
[stewart]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Metric/Stewart.lean#L123-L140
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Definitions.lean#L45-L70
[hinge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Tests/CAT.lean#L19-L44
[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Statements.lean#L38-L42
[covers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Definitions.lean#L102-L122
[lift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Tests/Covers.lean#L176-L197
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Main.lean#L63-L85
