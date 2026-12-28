# Note 215 · Why the wheel construction stops at five

**For $k=3,4$ every wheel of the following form with edge-connectivity at least $4k+1$ has a modulo $(2k+1)$ orientation.** This remains true with different gadgets along the rim, repeated ports and arbitrary extra edges inside each complete graph. Thus the obstacle in the [published construction][construction] persists even if the triangles are replaced entirely. This leaves the [paper's small-modulus problem][question] open for general graphs.

## Exact limit of this construction

Set $m=2k+1$ for $k\ge1$. Retain the [two-terminal gadget][gadget] consisting of a complete graph on $4k$ internal vertices and $d=2k+i$ two-edge paths from entry to exit through internal vertices, where $i\ge0$. Call the middle vertex of a path a port. Allow repeated ports. Replace the extra triangles by any loopless multigraph $H$ on the same vertices. Put a gadget on each rim edge of the [wheel with $4k+1$ spokes][wheel].

For fixed $k,i$, such a wheel with edge-connectivity at least $\min(4k+1,2d)$ and **no** modulo orientation exists exactly when

$$
k\ge 2i+3 .
$$

In particular, the two thresholds in Lean, $k=3$ for $i=0$ and $k=5$ for $i=1$, are exact for this family. This is a statement about its expressive power. The [upper bound on connectivity forcing an orientation][main] is unchanged.

**Above the threshold.** Use $q=k-i-1$ triangles and distinct ports. The [layout inequalities][layout] hold because $3q+d=5k-2i-3\ge4k$ and $3q,d\le4k$. The [internal cut bound][internal] and [wheel cut bound][cut] give the required connectivity. Since $q+i=k-1$, the [current obstruction][block] rules out residue $d-2i$. The [odd-spoke argument][walk] rules out an orientation. The top-level theorem specializes to $i=0,1$, while these component lemmas work for the full range here.

**Below the threshold.** Suppose $k\le2i+2$. We prove that *every* residue passes through each gadget. We only need that each vertex outside the ports has an incident edge of $H$. Otherwise its degree in the wheel is $4k-1$. Measure imbalance as out-degree minus in-degree. A passing [current][current] is the entry imbalance modulo $m$, with all internal imbalances divisible by $m$. Exit imbalance is then the negative of entry imbalance modulo $m$.

An elementary tournament test will be useful. Integer out-degrees of total $\binom n2$ are possible on $K_n$ if for every $t$ the $t$ smallest sum to at least $\binom t2$. Indeed, give each vertex as many slots as its desired out-degree and match each edge to a slot at one endpoint. The condition implies Hall's inequality for every collection of edges by looking at its endpoint set. Equivalently, for imbalances of the correct parity and total zero, the $t$ largest must sum to at most $t(n-t)$.

### If some added degree is odd

Pair up the $2s>0$ odd-degree vertices, orient an Euler tour in each augmented component, then remove the pairing edges. The remaining imbalance of $H$ is $+1$ or $-1$ on these vertices, equally often, and zero elsewhere.

In the complete graph prescribe opposite imbalances on these $2s$ vertices. Split the others into $r=2k-s$ vertices of imbalance $+m$ and as many of $-m$. By symmetry it suffices to test the $t$ largest values for $t\le2k$. For $t\le r$ their sum $tm$ is at most $t(4k-t)$ since $r\le2k-1$. For $r\le t\le2k$ the sum is $rm+t-r$. The concave cut bound dominates this line at both endpoints, since at $t=2k$ the sum is $2k(r+1)\le4k^2$. This realizes the prescription. Direct each path straight through either way. The $m$ possible counts $a=0,\ldots,m-1$ of backward paths give all residues $d-2a$.

### If every added degree is even

For the nontrivial connected components of $H$ let $h_j$ be their orders and put

$$
c=\min\left(k,\sum_j\lfloor h_j/2\rfloor\right),\qquad b=k-c.
$$

There is a bisection $A,B$ of the $4k$ vertices crossed by at least $2c$ edges of $H$. Allocate $c$ units among the components, at most $\lfloor h_j/2\rfloor$ per component. For $e>0$ units in a component with at least $2e+1$ vertices, two-color a tree on $2e+1$ of them. It supplies $2e$ crossing edges. If the component has just $2e$ vertices, a spanning tree supplies $2e-1$ and even cut parity gives the last one. Each color uses at most $2e$ vertices, so the sides can be filled to size $2k$.

If $b>0$, all nontrivial components were used in full. Their total order $u$ is at most $3c$. All $4k-u$ isolated vertices of $H$ are ports. Thus

$$
2k+i=d\ge4k-u\ge4k-3c,\qquad b\le i .
$$

Indeed $b>i$ would imply $c\le k-i-1$, hence $k\ge2i+3$. Each side still has at least $2b$ spaces before the isolated vertices are placed, so both sides get at least $b$ distinct ports. In total there are at least $4k-3c\ge k+3$ distinct ports.

Fix $0\le a<m$. We will pass $d-2a$.

* **$a\ge b$.** Orient $H$ by Euler tours and reverse $c$ crossing edges pointing from $B$ to $A$. There are at least $c$ in this direction. Start all paths forward. Reverse the entry legs of $b$ paths on side $A$ and the exit legs of $b$ paths on side $B$. Reverse both legs of another $a-b$ paths, possible since $a\le2k\le d-b$. Entry and exit now have opposite imbalances. At the internal vertices the total correction from $H$ and the paths is $+2\alpha_v$ on $A$ and $-2\beta_v$ on $B$, where both lists are nonnegative and each sums to $k$. Point all crossing clique edges from $A$ to $B$. Inside $A$ prescribe scores $k-\alpha_v$. Their total is $\binom{2k}2$, and every $t\ge1$ of them sum to at least $k(t-1)\ge\binom t2$. Reverse the analogous tournament for $\beta$ inside $B$. The final internal imbalances are $+m$ and $-m$.
* **$a<b$.** Here $a\le i-1=d-m$. Select $m$ paths using at least $k+3$ distinct ports if possible, or all $m$ distinct when $m<k+3$. This is possible by the count above. Each multiplicity $p_v$ is at most $k+1$. Put their ports into a class of size $m$, filling with other vertices. Direct both terminal legs of each selected path toward its port. Take $a$ of the remaining paths backward and all others forward. The entry imbalance is $d-2a$, while the terminal imbalances sum to $2m$. Orient $H$ by Euler tours. In the clique direct all cross edges from the other $2k-1$ vertices into the class. Use a regular tournament on those $2k-1$ vertices. In the class prescribe scores $k-1+p_v$, taking $p_v=0$ for unused vertices. They sum to $\binom m2$. Up to $2k-1$ vertices the baseline $k-1$ suffices for the tournament test. For $2k$ vertices the omitted score is at most $2k$, which suffices. The class has final imbalance $-m$ at every vertex and the other side $+m$.

The spokes can now be signed to sum to $m$, using $k$ negative signs. Around the rim choose currents whose successive differences are those signs modulo $m$. The sum condition closes the cycle and [balances each rim vertex][rim]. This also works with different allowed gadgets. Cutting off one whole interior costs exactly $2d$, so connectivity $4k+1$ forces $i\ge1$ in each gadget. For $k=3,4$ this puts every gadget below the obstruction threshold.

## Checks

[The integer checker](threshold.py) verifies 213 tournament score lists and 200,905 combinations of component orders and path counts through $k=8$. It also builds 80 explicit orientations across ten gadgets, checks every edge with multiplicity and recomputes every vertex imbalance. These include the first uncovered cases and repeated ports concentrated at a single vertex. [The log](threshold.log) records the results. The threshold proof is a written argument, with no claim of a formalization.

[question]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/sharpness.tex#L12-L18
[construction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples.lean#L21-L34
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples.lean#L39-L46
[gadget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Gadget.lean#L15-L32
[layout]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Gadget.lean#L34-L44
[internal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Gadget.lean#L80-L114
[block]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Gadget.lean#L129-L164
[wheel]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Wheel.lean#L54-L75
[cut]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Wheel.lean#L156-L187
[current]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Wheel.lean#L90-L101
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Wheel.lean#L111-L134
[rim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Wheel.lean#L103-L126
