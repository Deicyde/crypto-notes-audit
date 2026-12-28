# Note 216 · What if moving one vertex cuts three edges?

**That can be unavoidable on an actual outcome of the transferred rule, even for arbitrarily large graphs. [Theorem 1.1][main] survives.** The extra two edges in [Lemma 6.3][rebalance] are necessary. Separately, the two certified probabilities for edges of one color suffice to prove the theorem even if we discard the entire greedy rebalancing argument and move arbitrary vertices.

## When the extra two edges are necessary

Write $k$ for the number of edges cut and $d$ for the number of vertices by which the red side misses half the graph. Take $2j+1$ disjoint copies of one component, with $j$ copies entirely red and the rest entirely blue. Then $k=0$.

| Component | $d$ | Minimum bisection width |
| --- | ---: | ---: |
| Two vertices joined by three edges | 1 | 3 |
| The complete graph on four vertices | 2 | 4 |

In the first graph a bisection must split at least one component since each half has odd size. In the second each half has size $2\bmod 4$. Splitting just one component requires a two-two split, cutting four edges. Splitting two or more costs at least six. Both minima are achieved by dividing one blue component equally. Thus both graphs require exactly $k+d+2$ edges. The second graph is simple.

These outcomes have **positive probability for the actual rule**. By [transfer][transfer] and the [bounds in Proposition 7.1][good], each vertex has either specified color with probability at least $0.49999$, and each edge is cut with probability at most $0.08012$. In a four-vertex component let $X$ count vertices of the specified color. Unless $X=4$, we have $X\le X(4-X)$, the cut size. Consequently the chance of four such vertices is at least

$$
(4\cdot0.49999-6\cdot0.08012)/4=0.37981.
$$

In the two-vertex component the corresponding lower bound is $0.49999-0.08012/2=0.45993$, since the probability of splitting is at most $0.08012$. Different components use disjoint independent inputs by locality. A prescribed pattern therefore has positive probability for every finite $j$. This makes no claim that the pattern is typical.

[Lean's proof][greedy] grows the smaller side. If an edge crosses, taking its other endpoint removes at least one crossing and creates at most two. If no edge crosses, the new cut has size at most three. Thus the maximum of two and the cut size grows by at most one per move, covering both examples.

## Which inputs can actually need the two edges?

**Only a cut with no crossing edges can need them. On connected cubic graphs with at least eight vertices they are never needed.** Here is an independent argument.

When $d>0$, take components of the subgraph induced by the larger side. Move whole components until the remaining deficit $r$ fits in one component. Moving a whole component creates no crossings. For the last move use a connected set of $r$ vertices. This is always possible by growing a tree. It has at least $r-1$ internal edges, so at most $3r-2(r-1)=r+2$ edges leave it.

If $k>0$, start with a component touching the smaller side. If it supplies the whole deficit, start the connected set at a boundary vertex. One of the at most $d+2$ edges leaving this set was already crossing and now becomes internal, so the net increase is at most $d$. If the first component moves in full, it saves at least one crossing and uses at least one vertex. This absorbs the two extra edges in the final move.

If the graph is connected and $k=0$, all vertices have the same color. Take a shortest cycle. Its length $g$ is at most $N/2$ for $N\ge8$. This is immediate for $g\le4$, including loops and parallel edges. For $g\ge5$ the cycle has no chord and the third neighbors of its vertices are all distinct and outside the cycle. A common neighbor would give a cycle of length at most $\lfloor g/2\rfloor+2<g$. Extend the cycle to a connected set of $N/2$ vertices. It has at least $N/2$ internal edges, giving at most $N/2=d$ crossings. The threshold is sharp among even orders. On six vertices $K_{3,3}$ has minimum bisection width five, two more than the monochromatic deficit.

## A second route with arbitrary moves

Cubic graphs have even order by counting incidences. Moving any $d$ vertices from the larger side gives a bisection with at most $k+3d$ crossings, including when [loops and parallel edges][graphs] are allowed. The rounded bounds of Proposition 7.1 alone would give a leading coefficient of $1.5(0.08012)+3(0.00001)=0.12021$, above the target.

Instead use the actual probabilities $a,b$ that the two ends of a tree edge are both red or both blue, respectively. The cut probability is $1-a-b$. Equal endpoint marginals give absolute bias $|a-b|/2$. Using the [same transfer and variance argument][expected] with the [expected imbalance bound][balance], for radius $R$ on $N$ vertices,

$$
\frac{\mathbb E[k+3d]}{N}
\le \frac32(1-a-b)+\frac32|a-b|+\frac{3\cdot 2^R}{\sqrt N}
= \frac32-3\min(a,b)+\frac{3\cdot 2^R}{\sqrt N}.
$$

The [two edge certificates][pairs] and [truncation allowance][allow] used at the [actual call][call] give $\min(a,b)\ge0.4599386-10^{-12}$. Hence the leading term is at most $0.120184200003$. With $R=262385$ and [the formal size threshold][size] $N\ge 2^{525000}$, the last term is at most $3\cdot2^{-115}$. The sum is below $0.1202$. Some outcome therefore works even with arbitrary moves. This removes the dependency on Lemma 6.3 from the [previous two-event calculation](../../findings-56-58/Endpoints.md).

## Checks and limits

[The replay](balance.py) enumerates all 4,769 cubic edge multisets on labeled vertex sets of sizes two, four and six, including loops. It checks all 302,840 vertex sets against exact bisection widths and tests 421,088 connected choices for a partial move with a fixed component order. It also computes both component families through 101 copies and verifies the probability and cost arithmetic with rational numbers. See [output](balance.log). The general conclusions are written arguments taking the pinned transfer and probability estimates as inputs. We did not rebuild Lean.

~~~sh
python3 -B balance.py | diff -u balance.log -
~~~

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/intro.tex#L12-L14
[rebalance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L42-L50
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L14-L21
[good]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L72-L78
[greedy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Rebalancing.lean#L14-L47
[graphs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Definitions.lean#L4-L19
[balance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Balance.lean#L67-L79
[pairs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run.lean#L73-L77
[allow]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Truncation.lean#L102-L113
[call]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule.lean#L44-L57
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L9-L14
[expected]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L78-L102
