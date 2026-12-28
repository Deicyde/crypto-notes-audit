# Note 215 · How much expansion does the simple graph proof need?

**At $k=5$ a simple graph on 2,962 vertices already has edge-connectivity 21 and no modulo-11 orientation.** Applying [Lean's general construction][general] to its wheel gives 2,070,328 vertices. We get the smaller example by expanding only selected triangle vertices. The [claimed threshold of 22][least] survives. For $k=3,4$ the construction only certifies the lower bound $4k+1$ on the ordinary threshold.

## Which direction is needed?

The [equivalence][spec] compares guarantees over **all** graphs at a given edge-connectivity. In [one direction][proof], every simple graph has a loopless presentation with exactly one edge per unordered adjacent pair. The [cut and deletion tests][cut] agree because a cut of size below the threshold can be deleted, and a cut meeting the threshold survives any permitted deletion. [Counting heads and tails][digraph] gives the corresponding neighbor counts because there are no parallel edges. Conversely, requiring one direction at most excludes directed loops and, together with equality of the underlying graphs, selects exactly one direction per edge.

For the other direction expand each vertex of a loopless multigraph into a clique. [Summing the imbalances over that clique][contract] cancels every internal edge. Thus any modulo orientation of the expansion induces one of the old graph. This proves the [paper's transfer][paper] for every modulus in the statement, including zero with the convention of exact equality.

Reversing the implication **for a fixed graph** can fail. Take two vertices joined by two edges, $\ell=2$ and modulus 7. Direct one edge each way. The formal expansion uses cliques of order $|E|+\ell+1=5$, with different attachment vertices. Each attachment vertex has degree five. Its imbalance must be odd with absolute value at most five, ruling out divisibility by seven. Checking all 1,024 orientations of the first clique for each of the two possible old orientations confirms that none works. The equivalence of universal guarantees survives.

## A compact simple witness

Use the [sharpness parameters][params]
$$
i\in\{0,1\},\quad k\ge3+2i,\quad m=2k+1,\quad
\lambda=4k+i,\quad q=k-1-i,\quad d=2k+i .
$$

The [wheel][wheel] has a hub and $4k+1$ rim vertices, each joined to the hub. Between successive rim vertices put a fresh [gadget][gadget] with a complete graph on $4k$ inner vertices, $q$ added triangles and $d$ two-edge paths through distinct inner vertices.

Partition the triangles into $2+i$ nonempty groups. In each group use one common center and two new leaves per triangle. This uses $2+i+2q=4k-d$ inner vertices. Use the remaining $d$ as the path vertices. The [layout condition][gadget] allows a center to occur in several triangles. It asks for three distinct corners **within** each triangle. The [gadget cut bound][gcut] and [wheel cut argument][wcut] give edge-connectivity at least $\lambda$.

The [terminal obstruction][block] is unchanged. The forbidden current $d-2i$ modulo $m$ would force exactly $i$ reversed edges at each end by size and parity. Every inner vertex has odd degree. Choose $2k$ vertices with imbalances of one sign, hence of total magnitude at least $2km$. The complete graph contributes at most $4k^2$ across this cut, the triangles at most $2q$ and the paths at most $2i$, short by two. The [odd wheel][odd] forces every residue to occur. The signed sum of the spokes is an odd multiple of $m$, and the successive rim currents change by those unit steps modulo $m$.

Replace the centers and one leaf of each triangle by cliques of order $\lambda$. This expands $k+1$ vertices per gadget. For each clique use $4k-1$ different vertices for the original complete graph incidences. Give the two added incidences in each incident triangle to the remaining $1+i$ vertices, using both if there are two. Each doubled edge has an expanded endpoint with distinct attachment vertices for the two copies. The result is simple.

A cut splitting two cliques has at least $2(\lambda-1)$ edges. Splitting one with at least two vertices on each side costs at least $2(\lambda-2)$. A singleton split costs $\lambda-1$ internally. If no other edge crosses, put the old vertex on the larger side. The isolated vertex has between one and $\lambda-1$ external edges, all ending on its side. This gives a nontrivial old cut smaller than $\lambda$, impossible. Cuts respecting every clique keep their old sizes. Isolating all inner vertices of one gadget gives equality for $i=0$, and isolating the hub gives equality for $i=1$. Contraction still rules out a modulo orientation.

The order is exactly
$$
1+(4k+1)\big[4k+1+(k+1)(\lambda-1)\big].
$$

This is minimal **among simple graphs of edge-connectivity at least $\lambda$ obtained by replacing vertices of these wheel layouts by nonempty groups and retaining exactly the old edges between groups**, allowing any internal simple graphs. At most one corner per triangle can remain a singleton, since its three sides are doubled. The $d$ path vertices and at most $q$ unexpanded corners account for at most $d+q$ inner singletons, leaving at least $k+1$ expansions. Each old inner vertex has degree at most $4k-1+2q+2<2(\lambda-1)$. A group of size $2\le s\le\lambda-1$ needs at least $s(\lambda+1-s)\ge2(\lambda-1)$ external incidences to reach minimum degree $\lambda$. Thus every expanded inner vertex costs at least $\lambda-1$ extra vertices. No unrestricted minimality assertion is intended.

## Can local orientations lift at the actual parameters?

Yes. Fix external directions at a clique of order $n$ and write $e_v$ for each vertex's external out-degree minus in-degree. Assume $\sum e_v\equiv0\pmod m$. For odd $m$ and $n\ge2m-1$ there is always an internal orientation. This covers the original clique sizes in the sharpness proof and the compact case $i=1$.

Choose least nonnegative residues $s_v$ with $2s_v\equiv n-1-e_v\pmod m$. Their sum agrees modulo $m$ with $\binom n2$ and is at most that number. Add $m$ repeatedly to a smallest entry until the total is exact. The spread remains at most $m$. If the minimum is $c$, any $p\le2c+1$ entries sum to at least $\binom p2$. For larger $p$, the remaining $j=n-p$ entries satisfy $j\le 2(n-1-c-m)+1$. Their reversed scores $n-1-s_v$ therefore sum to at least $\binom j2$, which yields the same bound on the original $p$ entries. Give vertex $v$ exactly $s_v$ slots. Match each clique edge to a slot at either endpoint. The subset inequalities verify Hall's condition on the endpoint set of any collection of edges. Direct each edge out of its matched endpoint.

The preceding size $n=2m-2=4k$ fails for zero external imbalances. Half the scores would have to be $k-1$ and half $3k$, violating the subset inequality on the low half. In the compact case $i=0$ the attachments avoid this obstruction. All but one vertex have a single external edge. Direct their own complete graph cyclically with $2k-1$ outgoing edges each. At each such vertex orient its edge to the exceptional vertex oppositely to its external edge. All ordinary imbalances vanish and the remaining one is divisible by $m$ by summation. These local results require no assumption that the whole wheel can be oriented.

## Checks

[The script](simple.py) builds the full simple graphs at $(k,i)=(3,0),(5,1)$. For each it verifies the rotation symmetry and certifies a unit-capacity integer flow of value $\lambda$ to the hub from every vertex in one sector. This covers all source vertices by rotation and certifies every cut independently of the cut proof. It also checks the matching inequalities for every compatible sorted residue vector at $n=2m-1$ for $m=3,5,7,9$ and 10,782 compatible attachment patterns through $k=15$. Run `python3 -I -B simple.py` and compare the [log](simple.log). Nonorientability and the general statements above are written proofs. No enumeration of orientations of the large graphs is needed.

[general]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Cliques.lean#L69-L76
[least]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples.lean#L39-L46
[spec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Statements.lean#L152-L166
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples.lean#L48-L62
[cut]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/SimpleGraphs.lean#L10-L30
[digraph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/SimpleGraphs.lean#L35-L94
[contract]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Cliques.lean#L55-L65
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/sharpness.tex#L12-L14
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples.lean#L21-L34
[wheel]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Wheel.lean#L57-L74
[gadget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Gadget.lean#L16-L43
[gcut]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Gadget.lean#L80-L114
[wcut]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Wheel.lean#L156-L187
[block]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Gadget.lean#L129-L187
[odd]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Wheel.lean#L111-L138
