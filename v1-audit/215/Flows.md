# Note 215 · Can equal resistors already give the orientation?

**No. For every odd modulus $m\ge3$, there are simple graphs of edge-connectivity at least $2m+1$ where every least-energy current with equal resistors asks one cut to carry two units more than it can.** The current meets the exact boundary congruences of [Corollary 1.2][cor]. Rounding while preserving that boundary is impossible. The graph still has a strongly connected modulo orientation.

The [paper chooses the conductances][choose] before minimizing. The example shows why the choice matters. [Earlier work](../../audit-dec27/tight215/README.md) exhibited an obstruction to achieving certain **share bounds** on a graph of strength exactly $m$. Here the [edge-connectivity bound][strength] gives strength strictly greater than $m$, and the failure is in the **actual optimal currents** for a particular network. The statement in Lean and its proof both survive. We also give a quantitative alternative to taking a limit in the graph applications.

## When can we keep the exact boundary?

Use [the paper’s signed currents][current]. At each vertex the net current must be a multiple of $m$ with the parity of the degree. These are congruences modulo $2m$. An orientation requires signed values $+1$ or $-1$. Define the total overload

$$
L(g)=\sum_e\max(0,|g_e|-1).
$$

If $L(g)<2$, every cut with $c$ edges has absolute net current less than $c+2$. The net current is integral with the parity of $c$, so its magnitude is at most $c$. By [Gale–Hoffman][gale] a new current between $-1$ and $1$ realizes exactly the same boundary. Add one to each entry and divide by two. The resulting boundary is integral by parity, so [rounding][round] gives a zero-one vector. Doubling and subtracting one gives the orientation. This argument works for any prescribed out-degree residues, using boundary congruent to $2\alpha-\deg$ modulo $2m$.

The threshold **two** is attained in the counterexample below, even with equal resistors on a multigraph. A single overloaded edge need not obstruct rounding. A cut carrying more than its size always does.

## Six vertices, including the case $m=3$

Set $C=3m-2$ and $d=2m+1$. Split $C$ as evenly as possible into four positive integers $p_i$ and put $r_i=C-3p_i$. Each $r_i$ is positive and their sum is $C$. Take two centers $x,y$ and four other vertices $i$. Join each $i$ to $x$ by $p_i$ edges and to $y$ by $d-p_i$ edges. Give the two bundles total conductances $p_i$ and $r_i/3$ respectively, split equally within each bundle.

All six degrees are odd. A cut with the two centers on the same side has size at least $d$ if nontrivial. A cut separating them has size at least $\sum_i p_i=C\ge d$, since $p_i\le d-p_i$. Isolating any $i$ gives equality at $d$. For $m=3$ the four pairs of multiplicities are $(1,6),(2,5),(2,5),(2,5)$. The graph is 7-edge-connected.

Orient the reference edges from centers to leaves. Write $u_i,v_i$ for the two bundle currents, $t_i=u_i+v_i$ and $\beta_i=r_i/C$. The leaf boundary is $-t_i$ and the boundary at $y$ is $\sum_i v_i$. Each is an odd multiple of $m$. Equal currents within each bundle minimize its energy at fixed total. Completing the square gives

$$
\frac{u_i^2}{p_i}+\frac{v_i^2}{r_i/3}
=\frac{3t_i^2}{C}+\frac{(v_i-\beta_i t_i)^2}{h_i},
\qquad h_i=\frac{p_i r_i}{C}.
$$

The energy is at least $E_0=12m^2/C$. Equality holds for $t_i=m$, $v_i=m\beta_i$. Indeed $\sum_i\beta_i=1$, so the two center boundaries are $3m,m$. Conversely equality requires all $t_i=\pm m$ and $v_i=\beta_i t_i$. A weighted average of the four signs with strictly positive weights can be an odd integer only when all signs agree. **The only minimizing boundaries are**

$$
\pm(3m,m,-m,-m,-m,-m).
$$

At $x$ only $C=3m-2$ edges are available. Each carries magnitude $3m/C$ and their total overload is two. At $y$ each edge carries at most $m/(d-p_i)\le1$. For $m=3$ the minimum energy is $108/7$ and seven incident edges are asked to carry nine units. The [orientation theorem][statement] requires matching residues, so a different boundary can succeed.

## Equal conductances and simple graphs

First replace each $y$-bundle by a chain of $3d$ stages, each consisting of $d r_i$ parallel edges. Call the new multigraph $H$. Every edge now has conductance one. The internal degrees are even. The end parities are unchanged since $d r_i$ and $d-p_i$ have the same parity. A cut that splits a chain crosses at least $d$ edges. Otherwise its only possible nontrivial separation isolates $x$. The smallest $r_i$ need not be one, so the general conclusion here is connectivity **at least** $d$.

Across successive stages of a chain the totals agree modulo $2m$. Replace all of them by a common representative $v_i$ of smallest absolute value. This preserves the required endpoint residues. By Cauchy–Schwarz the old energy on the chain was at least $3d v_i^2/(d r_i)$. This is precisely the six-vertex cost. The optimum above lifts by using constant totals along the chains, spread evenly on each stage. The total overload is still two. Any minimizing current must compress to one of the two optimal boundaries, and compression leaves the boundary at $x$ unchanged.

To pass to simple graphs we need a positive energy gap. If $|\partial g(x)|\ne3m$, then

$$
E(g)\ge E_0+\gamma,\qquad \gamma=12m^2/C^3.
$$

Indeed after compression any $|t_i|\ge3m$ already costs an extra $24m^2/C$. Otherwise all $t_i=\pm m$. Unless the signs agree and the $y$ boundary equals that common value, $|\sum_i(v_i-\beta_i t_i)|\ge2m/C$, since all weights are positive multiples of $1/C$. In the excluded case $|\partial g(x)|=3m$. Cauchy–Schwarz and $\sum_i h_i\le C/3$ give the claimed gap, using $h_i\le (C/3)/4$.

Now [replace each vertex of $H$ by a clique][cliques] of the same odd order $N$, using different ports for different edges. Write $M$ for the edge count of $H$. Choose $N>M$ with

$$
2M(m+2)^2/N<\gamma.
$$

This simple graph retains edge-connectivity at least $d$. Every admissible current contracts to an admissible current on $H$, since internal contributions cancel and the sum of degrees in a clique has the parity of its cut. Its energy on external edges alone therefore obeys the preceding lower bound whenever the net current across the $x$ clique differs in magnitude from $3m$.

For the upper bound keep the optimal external currents on $H$. Set the desired boundary at each port to $+m$ or $-m$, summing to the old boundary at its vertex. This is possible since the old degrees match the needed parity and are at least the required absolute boundary divided by $m$. All unused vertices have desired boundary zero. These choices have exactly the right parity because $N$ is odd. In each clique the residual demands $z_j$ sum to zero and have magnitude at most $m+2$ on ports and zero elsewhere. Send $(z_i-z_j)/N$ from $i$ to $j$ on each internal pair. This realizes the residual with energy $\sum_j z_j^2/N$. Summed over all cliques, it costs less than $\gamma$. Hence **every** minimum on this unweighted simple graph has absolute net current $3m$ across the $C$ edges of the $x$ clique.

## Why the proof works, even with a finite perturbation

For a graph on $n\ge2$ vertices with $m$ edge-disjoint spanning trees, average the indicators of those trees to obtain $w$ with $w_e\le1/m$. Mix in a fraction $\delta=1/(m(n-1))$ of the uniform distribution on all spanning trees, with marginals $q$. Every tree has positive probability. [Lemma 3.3][weights] realizes the mixed marginals as shares. [Lemma 3.2][minimum] after scaling by $2m$ gives a current in the required residue class satisfying

$$
|g_e|\le m((1-\delta)w_e+\delta q_e),
\qquad L(g)\le m\delta\sum_e q_e=1.
$$

Thus one positive network works for all compatible prescriptions in [Theorem 1.1][statement], followed by the cut correction above. For strength $\tau>m$, start with a [normalized fractional packing][packing] and take $\delta>0$ small enough that $(1-\delta)/\tau+\delta<1/m$. Every magnitude is then strictly below one. Matching its exact boundary ensures every proper nonempty cut still has edges in both directions, as in the [formal proof][strong]. In particular this applies to the examples above after changing the conductances.

The same correction also reaches [Theorem 1.3][flow]. Write $\tau=p/q>1$ with positive integers $p,q$. The [target interval][interval] has endpoints $(p-q)/(2p)$ and $(p+q)/(2p)$. Use the normalized packing and the same mixture with $0<\delta<1/(p(n-1))$. Center the current at $1/2$ and choose its residue class so its boundary is integral. By Lemma 3.2 the sum of all distances outside the target intervals is at most $\delta(n-1)/2<1/(2p)$. Any violated cut inequality would miss by at least $1/(2p)$ since the boundary is integral and both endpoints have that denominator. Apply Gale–Hoffman and then Lemma 4.2. This gives the exact circular parameter, without rounding down a fraction or using an integer flow below two. [Finding 25](../../proof-scope/Flows215.md) remains confined to the edgeless boundary case.

These are alternative arguments in the graph applications. The [actual compactness proof][limit] works for more general real targets.

## Verification and limits

Run `python3 -B flows_energy.py | diff -u flows_energy.log -`. The [checker](flows_energy.py) uses exact fractions and inverts the grounded Laplacian directly. For eight odd moduli it checks all six-vertex cuts, tests the possible leaf signs against six odd choices of the second center’s boundary, and finds a separate strong modulo orientation by counting directed copies. It also checks the chain arithmetic and sufficient clique sizes. See the [results](flows_energy.log). The exclusion of all other boundary choices, the graph transformations and the finite alternative to the limit are written proofs. No expanded clique graph was enumerated and no upstream Lean project was rebuilt.

[strength]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intro.tex#L15-L23
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intro.tex#L33-L37
[choose]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/idea.tex#L28-L34
[current]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/idea.tex#L3-L19
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Rounding/Lemmas.lean#L16-L40
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Statements.lean#L28-L46
[cliques]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Cliques.lean#L18-L55
[weights]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intervals.tex#L39-L54
[minimum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Electrical.lean#L22-L42
[packing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/TreePacking.lean#L68-L79
[strong]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Rounding.lean#L112-L162
[flow]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Statements.lean#L74-L83
[interval]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/rounding.tex#L15-L25
[limit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intervals.tex#L56-L66
[gale]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs/Flows.lean#L67-L74
