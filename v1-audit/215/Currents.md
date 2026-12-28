# Note 215 · Exactly which currents can cross the two-terminal graph?

**The canonical construction blocks exactly two residues.** For the [parameters used in Lean][use], these are $\pm1$ at edge-connectivity $4k$ and $\pm2$ at $4k+1$, modulo $m=2k+1$. At the second threshold the graph can carry residue zero, but only with every terminal edge directed into the interior or every one directed out of it.

The [paper's sharpness claim][paper] survives. The [formal obstruction][block] needs only one forbidden residue. The [odd wheel][wheel] would have to carry every residue around its rim. This proves the negative half of the [threshold result][least]. The calculation below independently recovers the obstruction and constructs every allowed current. It concerns the particular lower-bound construction and leaves the small-modulus questions open.

## Exact criterion, including overlaps

Take $i\in\{0,1\}$, $k\ge3+2i$, $q=k-1-i$ and $d=2k+i$. Start with the complete graph on $4k$ vertices. Add the edges of $q$ triangles, retaining parallel copies, and $d$ two-edge paths from entry to exit through distinct internal vertices called ports. In [the formal layout][graph], each triangle has three distinct corners, and the triangles and ports together cover the interior. Triangles may overlap.

Let $\beta$ be the maximum number of these triangles that can simultaneously contain both colors under a two-coloring. Put $r=k-\beta$. Count backwards edges on the first legs of the paths by $a$ and on the second legs by $b$, relative to entry-to-exit traversal. The [current at entry][current] is $d-2a$. An orientation with all internal outdegrees minus indegrees divisible by $m$ exists **exactly** for

$$
a=b,\quad r\le a\le d-r,
\qquad\text{or}\qquad
i=1,\quad (a,b)\in\{(0,d),(d,0)\}.
$$

In particular, [the published choice][layout] has disjoint triangles, so $\beta=q$ and $r=1+i$. Stepping through $d-2a$ modulo $m$ gives the two missing residues above.

### Necessity

The total internal imbalance is $2(a-b)$. Since $m$ is odd and $d\le m$, this forces $a=b$ apart from the displayed exceptional pairs. Every internal degree is odd and at most $4k-1+2q+2<3m$. Thus each internal imbalance is $+m$ or $-m$.

For $a=b$, exactly $2k$ vertices have each sign. Sum over the positive side. Its required outflow is $2km$. The complete graph contributes at most $4k^2$ and the triangles at most $2\beta$, by [counting the crossing edges][cut]. A port contributes $+2$ only if the first leg is backwards and the second forwards. This can happen at most $\min(a,d-a)$ times. Hence $k\le\beta+\min(a,d-a)$.

### Sufficiency

Fix a coloring achieving $\beta$, calling one color positive and the other negative. In each split triangle choose one corner of each color. Direct both routes in the triangle from the positive corner to the negative one. Each receives an imbalance of $+2$ or $-2$ respectively. Direct all unsplit triangles cyclically.

There are at least $d-2\beta\ge2r$ ports outside the chosen corners. Choose $r$ of them to supply $+2$ and another $r$ to supply $-2$, by directing both legs away from or toward the port. Among the remaining paths, direct $a-r$ backwards and the rest forwards. This gives the requested counts when $r\le a\le d-r$.

Keep only the signs of the chosen corners and ports. There are $k$ contributions of each sign, counting repetitions. Extend to two classes of $2k$ vertices each. Send every complete-graph edge between classes from positive to negative. In the positive class let $c_v$ count the contributions at vertex $v$. The required outdegree inside that class is $k-c_v$. Use the same prescription with all arrows reversed in the negative class.

To realize these outdegrees, their sum is $\binom{2k}{2}$ and on any $s\ge1$ vertices they sum to at least $sk-k\ge\binom{s}{2}$. Start with any tournament. From a vertex above its target follow directed edges until reaching one below target. Such a path exists. Otherwise the reachable set would have no outgoing edges and more total wins than its targets, contradicting the subset inequality. Reversing the path reduces the sum of absolute deviations by two. This proves existence even when many triangles share one corner.

For $d=m$ direct all terminal edges into the interior. Point every complete-graph edge between the $2k-1$ nonports and $2k+1$ ports toward the ports. Orient each odd class regularly by having each vertex beat the next half of its opponents around a circle. Direct the triangles cyclically. The imbalances are $+m$ at nonports and $-(2k-1)-2=-m$ at ports. Reversal gives the other exceptional pair.

## How much latitude does the layout allow?

For any $j\ge1$ and $k\ge14j+3+2i$, use $j$ disjoint copies of the seven triples $x+\{0,1,3\}$ modulo seven. Put the remaining triangles on fresh, disjoint triples. These occupy $3q-14j$ vertices, enough with the $d$ ports to cover the interior. Place ports on all uncovered vertices first.

Every pair in a seven-vertex copy occurs exactly once. Any two-coloring has at least nine same-color pairs, whereas seven split triples would contribute only seven. Coloring one triple red and its complement blue splits the other six. Thus $\beta=q-j$, and exactly $2j+2$ residues are missing, namely $\pm(1+i+2u)$ for $0\le u\le j$. At $k=17,i=0$ this gives four forbidden residues $\pm1,\pm3$. The lower bound needs no uniformity beyond the one residue Lean excludes.

## Exact checks

Run `python3 -I -B currents.py` and compare the [log](currents.log). At the first admissible $k$ for each threshold, every interior vertex belongs to exactly one added triangle or path. The [counter](currents.py) groups all orientations of those edges by their terminal counts and internal imbalance histogram. It then counts labeled tournaments with each compatible degree list by removing one vertex and enumerating how many wins it has against each degree class. This counting method does not use the criterion to prune terminal pairs. Direct enumeration checks the tournament recurrence through six vertices.

| $k$ | $i$ | Assignments outside the complete graph | Internally balanced orientations | Missing residues |
|---:|---:|---:|---:|---:|
| 3 | 0 | 262,144 | 64,723,829,760 | 1, 6 |
| 5 | 1 | 2,147,483,648 | 113,352,475,807,352,453,884,491,202,560 | 2, 9 |

A separate constructive check verifies all internal imbalances and both terminal counts for every allowed pair in 14 layouts, including eight coincident triangles and two seven-vertex blocks. The general criterion is a written proof.

[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples.lean#L21-L34
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/sharpness.tex#L12-L17
[block]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Gadget.lean#L129-L187
[wheel]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Wheel.lean#L111-L138
[least]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples.lean#L36-L46
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Gadget.lean#L15-L32
[current]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Wheel.lean#L90-L99
[layout]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Gadget.lean#L34-L43
[cut]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Gadget.lean#L47-L63
