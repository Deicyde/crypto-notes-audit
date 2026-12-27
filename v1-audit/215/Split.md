# Note 215 · Can saturated partitions obstruct an exact boundary?

**No.** A single positive network can fail to meet the edge budgets, as the [three-vertex example][prior] shows. Nevertheless the full [interval theorem][stmt] has a finite proof. At most $n-1$ positive networks on the graph or its minors suffice for every target, even with irrational lengths. This avoids the [limit of currents][limit] in the graphic case. The interval theorem gives the [orientation bound][use] even at equality.

## A finite construction

Subtract the interval centers and adjust the target by their boundary. Suppose first that the partition inequalities hold. Delete loops and edges of zero length, giving them centered value zero. The remaining graph is connected, since otherwise its components violate a partition inequality. Write $s$ for the lengths. A partition into $r$ parts is tight if its crossing edges have total length $r-1$.

If a tight partition has $1<r<n$, contract its parts to get a quotient on $r$ vertices and retain the graph induced on each part. All these graphs satisfy the inequalities. Coarsen the partition for the quotient. For an internal graph, refine just its part and subtract the tight equality.

First solve on the quotient with targets summed over each part. Subtract the resulting edge contributions at the actual endpoints. Within each part the residual sum is now an integer. Subtract that integer from one vertex so the sum becomes zero, preserving every residue. Solve separately inside the parts. Single vertices require no work. Each remaining edge is used once, and the number of terminal networks is at most $n-1$ because
$$
(r-1)+\sum_{B}(|B|-1)=n-1.
$$

## Why a terminal network works

The following argument needs no integrality of $s$. Some distribution on spanning trees has its vector of edge probabilities $q$ bounded by $s$. To see this, minimize $\sum_e(q_e-s_e)_+^2$ over the convex hull of tree indicators. Put $a=(q-s)_+$. If $a\ne0$, differentiating toward any tree gives
$$
a(T)\ge a\cdot q>a\cdot s.
$$
But take a tree by adding edges in increasing order of $a_e$, skipping cycles. After processing costs at most $t$, its forest spans the components of those edges. If there are $r(t)$ components, exactly $r(t)-1$ tree edges cost more than $t$. The total length of all edges costing more than $t$ is at least that large by the component partition. Integrating over $t\ge0$ gives $a(T)\le a\cdot s$, a contradiction.

At a terminal node only the trivial and all-singleton partitions can be tight. Let $u$ be the average of all tree indicators. For small enough $0<\delta<1$, the lengths $(s-\delta u)/(1-\delta)$ remain nonnegative and satisfy all partition inequalities. Indeed $u$ has the required equality on both possible tight partitions, all lengths are positive and the remaining slacks form a finite list of positive numbers. Apply the preceding argument to these lengths and mix in the uniform distribution with weight $\delta$. This gives every tree positive probability and respects the original budgets. Now the [two network lemmas][network] supply positive conductances and a current realizing the target within every interval. The congruence at the omitted vertex follows from the zero total. Restoring the centers gives the required original intervals and target. All splits and conductances can be fixed before choosing the target.

## Can the partition requirement still be too strong?

There is a single impossible target for every deficient partition, without taking the [limit in the converse][converse]. Suppose the $r$ parts have total crossing length $r-1-\delta$ with $\delta>0$. Write $u_i$ for half the sum of the lengths incident to part $i$ from outside. Use part targets $u_i+\delta/r$. Their sum is $r-1$, so subtract that integer on the last part to make the sum zero. Each target can be placed at one vertex of its part.

A realized part boundary would be at most $u_i$, and congruent to $u_i+\delta/r$ modulo one. It would therefore be at most $u_i+\delta/r-1$. These upper bounds sum to $-1$, contradicting conservation. This remains impossible after any zero-sum perturbation of the part targets by less than $\delta/r$ each, since every unadjusted target still exceeds $u_i$.

## How many networks can the splitting proof require?

Label the vertices $1,\ldots,n$. For each $j>1$ give edges from $j$ to earlier vertices total length one, with positive length to both $1$ and $j-1$ (the same vertex for $j=2$). Two examples are the simple complete graph with lengths $1/(j-1)$ and a multigraph with one edge to $1$ and $m-1$ edges to $j-1$, all of length $1/m$, for any $m\ge2$. The latter packs $m$ disjoint spanning trees by choosing one parent per vertex in each tree.

A block of size $b$ has internal length at most $b-1$. For $b>1$ equality requires a prefix, since every vertex except the smallest must have all its parents inside. Conversely prefixes attain equality. The total length is $n-1$, so the only tight partitions consist of a prefix and the remaining singletons. Splitting at any intermediate prefix leaves two graphs of the general weighted class above. In the quotient the prefix becomes vertex one, and the quotient can have parallel edges even for simple input. Whenever at least three vertices remain, a tree can avoid the entire bundle between $1$ and $2$ by using vertex $3$. Every tree uses at most one such edge. Thus a full-support tree distribution gives the bundle total probability below one, impossible under the budgets since the total forces equality on every edge. Recursion to full-support distributions therefore needs exactly $n-1$ terminal networks here. This lower bound concerns that specific proof strategy.

The [exact replay](split.py) checks all partitions through eight vertices in three families. For each family it also solves all 1,296 zero-sum residue targets of denominator six on five vertices with shifted intervals. In descending vertex order, take the residual modulo one in $[-1/2,1/2)$ and send it to earlier vertices in proportion to the lengths. The [log](split.log) records the checks. We used the two network lemmas as inputs and did not rebuild Lean.

## From currents all the way to an orientation

The [second check](prism.py) uses a six-vertex graph with two doubled triangles joined by one matching of size three. Three disjoint spanning trees are obtained by using a different matching edge and omitting a different side of each triangle in each tree, assigning the two copies separately. The cut between the triangles proves strength exactly three. At lengths $1/3$ it is tight. A single positive network cannot fit because some trees use more than one matching edge.

Split across this cut. In the quotient, send the required residue in $[-1/2,1/2)$ equally along the three matching edges. In each triangle the new vertex targets have integral sum. Take their fractional parts, whose sum is an integer $k$, and subtract one from the largest $k$ entries. These representatives $r_i$ sum to zero and have spread at most one. Give each directed copy $ij$ current $(r_i-r_j)/6$. The boundary at $i$ is $r_i$ and every centered current has magnitude at most $1/6$.

We shifted the currents back by $1/6$, scaled them by three as in the proof and looked for a zero-one vector with the **same integral boundary** among all 32,768 choices. Reversing the selected edges attained all 243 compatible out-degree prescriptions modulo three. The [log](prism.log) records the counts. This checks ordinary orientations. The strict threshold for strong connectivity is separate.

~~~sh
python3 -B prism.py | diff -u prism.log -
python3 -B split.py | diff -u split.log -
~~~

[converse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intervals.tex#L68-L72
[prior]: ../../audit-dec27/tight215/README.md
[stmt]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Statements.lean#L114-L119
[limit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intervals.tex#L56-L66
[network]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intervals.tex#L25-L54
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/rounding.tex#L22-L38
