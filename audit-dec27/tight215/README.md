# Note 215 · Can one positive network deliver the exact bound?

**Sometimes no, even on three vertices.** At the exact threshold of [Theorem 1.1][orientation] every compatible out-degree prescription is attainable, but no positive choice of conductances on the graph below can meet all the edge budgets. The [paper][limits] and [Lean proof][compact] take a limit of currents. That distinction is essential to the argument. We found no defect in the theorem.

## The same graph tests two quantifiers

For any integer m ≥ 2 take vertices a, b, c with m parallel edges ab, one ac, and m − 1 copies of bc. Pair each ab edge with a different edge incident to c. These m disjoint spanning trees certify strength at least m. The cut around c gives equality.

The [formal statement][lean] requires **every** compatible prescription to have a strongly connected orientation exactly when the strength exceeds m. For this family at equality, precisely m² − m of the m² compatible prescriptions have a strong solution.

Write A, B, C for the three requested residues in the range 0 through m − 1. Their sum must be divisible by m because there are 2m edges.

* If C = 0, all m edges incident to c must point the same way. A strong solution is impossible. Direct all of them out of c and A of the parallel edges from a to b. This realizes the prescribed residues.
* If C is positive, direct the single ac edge from c to a. Send m − C edges from b to c. Direct A edges from a to b, using m when A = 0. These choices give a directed triangle. The out-degree at b has the required residue by the total count.

[Orientation.lean](Orientation.lean) proves the two cases for all m in a model that counts copies in each direction. Every nontrivial cut has a singleton side, so a strong orientation is equivalent here to having at least one incoming and outgoing edge at each vertex. This also checks the order of quantifiers used in the [converse][converse] and the [rounding argument][rounding].

## Why taking a limit matters

Give every edge budget 1/m. The [partition inequalities of Theorem 3.1][interval] hold, as witnessed by the packing. The average indicator of those m trees assigns exactly 1/m to each edge.

With positive conductances, the probability of a tree is proportional to the product of its conductances. The chance of using an edge equals its electrical share. This follows by differentiating the logarithm of the [tree sum][matrix] with respect to the logarithm of the conductance, as in [Lemma 3.3][conduct]. Every tree uses at least one edge incident to c, and m − 1 trees use two. The latter all have positive probability. Therefore the sum of shares at c exceeds one, whereas their budgets sum to one.

There is also a direct check. Let s, u, v be the total conductances on ab, ac, bc. Grounding c gives determinant D = s(u+v)+uv. By the [share definition][shares] the two groups touching c have shares u(s+v)/D and v(s+u)/D, adding to **1 + uv/D**. Taking each ab conductance equal to 1 and all others equal to t gives excess (m−1)t / (m²+(m−1)t). All individual shares tend to 1/m as t decreases to zero. At zero the network is disconnected.

The proof [first allows positive error][approx] and then uses compactness of the bounded currents whose boundaries have the required residues. The closedness argument preserves those residues in the limit. The proof never needs to invert that singular limiting matrix.

## Exact criterion for positive rational budgets

The example generalizes. Consider a finite connected loopless multigraph on v+1 vertices, v ≥ 1, with positive edge budgets pₑ/d for positive integers pₑ and d. Assume the partition inequalities. Call a partition into r+1 parts **tight** if its crossing edges have total budget r.

**Positive conductances with every share within budget exist if and only if every spanning tree crosses each tight partition exactly r times.** Necessity follows by the same expectation argument. Each tree has at least r crossing edges and positive probability. Any tree with more would force the average above r.

For sufficiency, let T count all spanning trees, k = Tv. Make kpₑ parallel copies of each edge and reserve one copy of every tree, using distinct edge copies. At most T copies of any edge are needed. Aim to pack kd − T further disjoint spanning trees in the remaining graph.

For a partition as above let P be the sum of the crossing pₑ, and let L be the total number of crossings in the reserved trees. The remaining packing test is

$$kP-L \ge (kd-T)r \quad\Longleftrightarrow\quad L-Tr \le k(P-dr).$$

For a tight partition the left side of the second inequality is zero by assumption. Otherwise P − dr is a positive integer and L ≤ Tv = k. Hence the [spanning-tree packing theorem][packing] gives the required trees. Project the copies back to the original edges. Uniform sampling among all kd trees now includes every tree with positive probability and uses each edge with probability at most pₑ/d. [Lemma 3.3 in Lean][native] realizes those marginals by positive conductances.

At the same strength m on a tree with each edge replaced by m parallel copies, uniform independent choice in each bundle gives every tree positive probability and exactly the required shares. The obstruction depends on the tight partitions, beyond the value of the strength.

## Reproduction and scope

Run `sh replay.sh` here with Lean 4.34.1 via elan and Python 3.10 or later. The [runner](replay.sh) checks [ten axiom reports](expected.log) and repeats [the exact enumeration](limits.py) against [its log](limits.log).

[Residual.lean](Residual.lean) proves the simultaneous integer inequalities for reserving every tree, the failure for the displayed family at every admissible scale, and the strict numerator inequality for positive integer conductances. Common scaling covers rational conductances. The statement for positive reals follows from the displayed identity. The correspondence with graph partitions, tree packing, the electrical argument and the compactness step are written deductions using the pinned source. These standalone files import Std and do not rebuild the upstream proof.

The independent enumeration checks 11,439 compatible prescriptions for m from 2 through 32, with a second labeled-edge enumeration through m = 7. It compares the tree sums with direct Laplacian inversion on 186 positive networks and tests 625 other graph and modulus combinations. These are finite controls.

[orientation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intro.tex#L15-L29
[interval]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intervals.tex#L7-L13
[limits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intervals.tex#L56-L66
[conduct]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intervals.tex#L39-L54
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Statements.lean#L28-L40
[rounding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Rounding.lean#L112-L162
[converse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Sharpness/StrongConnectivity.lean#L45-L63
[approx]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Boundaries.lean#L32-L63
[compact]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Electrical/Limit.lean#L23-L43
[matrix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Electrical/Determinant.lean#L31-L54
[shares]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Electrical/Networks.lean#L17-L38
[packing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/TreePacking.lean#L43-L68
[native]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Electrical.lean#L112-L145
