# Note 215 · A sharp distinction between ordinary and strong orientations

**No main-theorem defect identified.** For $k\ge1$, the [paper][paper] guarantees a strongly connected orientation with equal out-degree and in-degree modulo $m=2k+1$ at edge-connectivity $2m$. The [sharpness result][sharp] asks when even an ordinary modulo orientation is guaranteed. The distinction matters for small moduli.

| Guarantee for every graph at that edge-connectivity | What the bounds establish |
| --- | --- |
| Strongly connected modulo orientation | $2m$ for **every** odd $m\ge3$ |
| Ordinary modulo orientation | $2m$ for odd $m\ge11$. For $m=7,9$ the paper leaves $2m-1$ or $2m$. For $m=3,5$ it gives the upper bound $2m$. |

## Why the strong threshold is sharp even at small moduli

Take the simple complete graph on $2m$ vertices. Its [edge-connectivity is $2m-1$][complete]. Every vertex has odd degree $2m-1$. In a modulo orientation its out-degree minus its in-degree is therefore $+m$ or $-m$. Since these differences sum to zero, exactly $m$ vertices have positive difference.

Summing over those $m$ vertices cancels their internal edges. The net outflow is $m^2$, exactly the number of crossing edges. **Every crossing edge points out.** No directed path can return to that side. An ordinary modulo orientation does exist. Split the vertices into two groups of $m$, orient all crossing edges one way, and within each group direct edges cyclically from each vertex to its next $k$ neighbors. This realizes those differences.

Together with [Corollary 1.2 in Lean][cor], this proves the first row for simple graphs and multigraphs alike. The example cannot settle the ordinary threshold for small moduli.

## Why strict inequality matters

Here is an independent deduction from the [rounding and interval lemmas][round]. On a **connected** graph, a strongly connected modulo-$m$ orientation exists exactly when a circular flow exists at some $r<2+1/k$. The [ordinary equivalence][ordinary] permits equality.

* Given the strong orientation, take it as the reference. Each directed edge lies on a directed cycle. Adding one such cycle per edge gives a strictly positive circulation $c$. The vector $h=(k/m)\mathbf{1}+\delta c$ has integral boundary because the all-ones vector has boundary divisible by $m$. Choose $\delta>0$ small enough that every entry is strictly between $k/m$ and $(k+1)/m$. Finiteness lets us fit these entries in $[1/r,1-1/r]$ for some $2\le r<m/k$. Lemma 4.2 gives the flow.
* Conversely, a flow below that threshold gives $h$ in the same open interval with integral boundary. Round $g=mh-k\mathbf{1}$ to a zero-one vector $z$ with the same boundary. Reverse edges with $z_e=1$. The new imbalance is $\partial(\mathbf{1}-2z)=m\partial\mathbf{1}-2m\partial h$, divisible by $m$. The circulation $g-z$ is strictly positive in the new directions. Conservation forces every nontrivial cut to be crossed both ways, giving strong connectivity.

A single vertex with no edges works at $r=2$. Without connectivity, two disjoint cycles admit a circular 2-flow but cannot be strongly oriented.

## Checks on the actual implications

- [Edges have distinct identities][edges]. Parallel edges are counted separately. A loop contributes once to each degree and never crosses a cut. [Theorem 1.1][prescribe] quantifies over all compatible degree prescriptions. [Strict strength above $m$][strength] is needed to guarantee strong connectivity for **every** prescription. The [corollary][cor] chooses $(k+1)\deg(v)$ and handles fewer than two vertices separately.
- The [ordinary threshold in Lean][spec] requires balance alone. The [lower-bound construction][wheels] rules out ordinary orientations at $4k$ for $k\ge3$ and $4k+1$ for $k\ge5$. The [simple-graph reduction][cliques] preserves the cut guarantee and transfers orientations back by summing over each clique. The [conversion to simple graphs][simple] counts neighbors only after ruling out parallel edges. The [odd-cut threshold][odd] minimizes over odd indices only. Thresholds $4k+2$ and $4k+3$ impose identical conditions on odd cuts.
- [Theorem 1.3][packing] uses the packing bound. [Theorem 1.4][oddproof] gives a strictly smaller real flow parameter, including for disconnected graphs. The integer conversion to 6 invokes the guarded equivalence. [Finding 25][audit] affects only edgeless inputs at integer bounds 0 and 1. The [planar corollary][planar] uses the real bound on the dual. In the original graph, deleting duplicate edges preserves adjacency and odd girth.

## Finite check

[The script](thresholds.py) checked both equivalences on 646 connected labelled graphs with two through four vertices and up to two edges per pair, for $m=3,5,7$. For a fixed direction on each edge, [Gale–Hoffman][gale] makes the flow test $m|a-b|\le a+b$ on each nontrivial cut with $a$ edges out and $b$ in. This follows by comparing $a$ with $b(m+1)/(m-1)$ and conversely. Strict inequalities test a smaller parameter because there are finitely many cuts. Existence is compared across orientations. The orientations themselves may differ.

Among all 32,768 orientations of $K_6$, exactly 80 are balanced modulo 3. The partition argument predicts this count independently. Choose the three positive vertices in 20 ways and a cyclic triangle on each side in two ways apiece. None of the 80 is strongly connected. Exactly 2,640 admit a positive circular 3-flow in their own directions. To check the strict case independently, the one-vertex cuts force every imbalance to be $+1$ or $-1$ for a positive 3-flow. The three positive vertices then give equality in the cut test, so a smaller parameter is impossible.

Run `python3 -B thresholds.py | diff -u thresholds.log -` against the [recorded results](thresholds.log). The general arguments above are written deductions. No Lean rebuild was run.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intro.tex#L13-L37
[sharp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/sharpness.tex#L12-L18
[complete]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Sharpness.lean#L23-L32
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Rounding.lean#L164-L184
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Rounding/Lemmas.lean#L16-L65
[ordinary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Rounding/Lemmas.lean#L93-L112
[edges]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Definitions.lean#L44-L89
[prescribe]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Rounding.lean#L111-L162
[strength]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Sharpness.lean#L54-L56
[wheels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples.lean#L21-L46
[cliques]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Cliques.lean#L41-L73
[odd]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples.lean#L64-L76
[packing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Rounding.lean#L41-L73
[oddproof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/OddCuts.lean#L38-L65
[audit]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/proof-scope/Flows215.md#L3-L9
[planar]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar.lean#L59-L78
[gale]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs/Flows.lean#L67-L74
[spec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Statements.lean#L149-L171
[simple]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/SimpleGraphs.lean#L35-L49
