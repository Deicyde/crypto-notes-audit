# Note 185 · What can a near-optimal cubic cut tell us?

**Every bisection at or below the formal cubic threshold times $1+2^{-89}$ can be decoded into a satisfying assignment.** This is for the explicit reduction with known construction data. The assignment gives a perfect proof for either verifier in [finding 111][finding] and a new cut for the target reduction. It need not preserve the proof symbols, variable signs, or exact cost of the supplied cut.

[Theorem 1.1][paper] gives the gap on general graphs and cites a reduction to exclude a scheme on cubic graphs. Lean proves the [same explicit gap on cubic graphs][formal] via its own [construction][lift]. [Theorem 1.2][paper] and the [Lean exports][exports] concern Uniform Sparsest Cut on general graphs. **The cubic sparse result below is an additional consequence** of applying that same construction to the sparse graph. Neither theorem claims that every small bisection is literally a doubled old cut. [Finding 90][clouds] and the [second-best examples][second] disprove that reading of the [source comment][comment]. The inverse inequality is sufficient.

## What transfers

Let $v\ge2$ be the old order. Put $d=2(v+t)$ for a nonnegative integer $t$. Each old vertex becomes a cloud of $d$ cycles of length $d$. Write $p$ for an old cut's edge count, $C$ for the new one.

| Original problem | Construction and allowed input | Recovered cut |
|---|---|---|
| Bisection, integer threshold $b$ | Use the actual $t=4b+2$. Equal sides and $C\le(1+2^{-89})2b$ | Equal sides and $p\le (1+2^{-89})b$ |
| Uniform sparsity, $0<(1+2^{-93})b'\le1$ | Any $t$, for example zero. Nonempty sides of sizes $s,u$ and $C/(su)\le(1+2^{-93})2b'/d^4$ | Nonempty sides of sizes $x,y$ and $p/(xy)\le(1+2^{-93})b'$ |

Lifting whole clouds multiplies crossing counts by two, each side size by $d^2$ and sparsity by $2/d^4$. This proves completeness with the thresholds in the table. The explicit sparse instance below meets the table’s upper restriction on the threshold. Conversely, the table preserves both strict no-instance gaps. In the sparse case $t=0$ gives $4v^3$ vertices. The adjacency rule is the same [polynomial-time construction][lift], now with no padding indices. Multiplication of the binary rational threshold by $2/d^4$ costs polynomial time. This complexity argument is a written deduction about these specific instances. The paper already [discusses stronger hardness results][related].

### Charging only the ports which can add a crossing

Use the [original cycles and links][links]. Off the diagonal, position $j$ on cycle $i$ is paired with position $i$ on cycle $j$. The diagonal position is the cycle's port. The two ports for every old neighbor connect to the other cloud. The remaining ports pair locally. This works for every allowed long cycle and every consistent [vertex numbering][labels].

In each cloud round to the side with more **whole** cycles. Either choice works in a tie. Let $a\ge b_0$ count whole cycles on the chosen and opposite sides, $h$ count split cycles, and $r=h+b_0$. A stray cycle is one with a node on the wrong side. The internal crossings excluding port links number at least $2h+ab_0$, from the two exits on each split cycle and one transpose edge for each opposite pair of whole cycles.

A local port link cannot become crossing. At most $e\le r$ stray cycles have external ports. Also $e\le d-2$ because both ports indexed by the cloud's own old vertex stay local. Thus
$$
2h+ab_0\ \ge\ r+e.
$$
For $a\ge2$ or $b_0=0$, the left side is at least $2r$. The one delicate case is $a=b_0=1$. Now $r=d-1$, and the left side is $2r-1$, just enough because $e\le r-1$. This improves the accounting in [the earlier proof][clouds].

Let $R=\sum r$. Every new crossing port link is charged to a changed external endpoint, at most once per such port. Summing pays for the rounded cost **and** the following surplus, with $x$ the number of clouds rounded to the first side and $y=v-x$.
$$
2p+R\le C,\qquad |s-d^2 x|\le dR. \tag{1}
$$
The second estimate follows because at most $d$ nodes change per stray cycle. When $R=0$ the original cut is a whole-cloud lift. [Charge.lean](Charge.lean) and [priced](Inverse.lean#L14-L95) prove (1) on the extracted graph, including the two local ports and the inverse for the actual edge count.

### Balance and the sparse denominator

For a qualifying bisection, $C\le4b$ and $2C<d$. Since $s=vd^2/2$, (1) implies $|v-2x|d\le2R<d$. Thus $2x=v$ [exactly](Inverse.lean#L233-L245). The new surplus also forces $2p<C$ for any cut that is not a whole-cloud lift.

For sparsity, set $A=xy$. The product at the rounded side sizes is $d^4 A$. Moving a positive distance $z$ from those sizes changes the product by at most $vd^2 z-z^2$. Since $z\le dR$ and $2v\le d$,
$$
2su\le d^4(2A+R),
$$
strictly when $R>0$, including zero net movement. Suppose $s,u>0$, $0\le\tau\le1$ and $C/(su)\le2\tau/d^4$. Then
$$
2p+(1-\tau)R\le 2\tau A. \tag{2}
$$
If $R>0$, (1) forces $\tau>0$ and (2) is strict. Therefore $A>0$ and $p/A<\tau$. If $R=0$, properness and the non-strict bound follow from whole-cloud scaling. This [proves properness](Inverse.lean#L199-L231) even when it initially seems possible to round everything onto one side.

In fact **for every simple old graph of order at least two the sparse optimum scales by exactly $2/d^4$, and every optimum is a whole-cloud lift**. A proper old cut has sparsity at most one because there is at most one edge per separated pair. Apply the preceding argument with $\tau$ equal to the old optimum. This includes disconnected graphs and odd orders.

## From the rounded cut to a proof

The remaining claims use precisely the [explicit four-test reductions and decoder][decode]. Fix a common topologically numbered NAND circuit with output among its wires, no primitive constants and all gate inputs already available. Use either the printed or formal arithmetization and its own equations, with fixed field parameter $j\ge91$, any permitted cube embedding, exact row listing and either [attachment convention][attachments]. Keep the circuit, construction data and numberings. These are available during reduction. There is no claim about inferring the cloud labels from a bare unlabelled graph, an arbitrary system satisfying the abstract PCP interface, or the external reduction cited in the paper.

Write $J$ for the actual row count, including all repetitions, $m$ for the number of parity variables, $k=5610$, $g=2^{-63}$, $\alpha=22/512$, and $c=\bar c+\alpha/2+g/8$ for the [honest unit cost][cost]. In particular $0\le c<2^{24}$.

* **Bisection.** The [original threshold and balance argument][bis] has $B=k^2J$, $b=\lfloor cJ\rfloor$ and fewer than $B$ auxiliaries, with equally many isolated vertices. A split clique costs at least $B-1\ge b+J$. Otherwise the two anchor cliques of size $mB$ cannot share a side. The side volumes force the number of variable cliques on each side to differ from $m/2$ by less than one. Here $m$ is even. A violation rate $w\ge\alpha+g$ now costs at least $b+gJ/4>(1+2^{-89})b$.
* **Sparsity.** In the [sparse construction][sparse], take $J$ **after** the $m$-fold repetition. Put $B=2^{110}J$, $M=mB$, $H=2k^2+c$ and $D=(3M/2)^2$. The [exact threshold][threshold] is $b'=HJ/D$. Since $H<2^{27}$ and $M\ge2^{110}J$ with $J\ge1$, $\tau=(1+2^{-93})b'<1/8$, as needed above. A split clique, a side containing only auxiliaries, joined anchors or $w\ge\alpha+g$ already gives sparsity at least $(H+g/4)J/((1+2^{-96})D)>\tau$. This uses the original imbalance correction, without assuming equal sides. The last strict comparison follows from $H+g/4<2^{27}$ and $(1+2^{-93})(1+2^{-96})(1-2^{-92})<1$.

Orient signs by the anchors. In both cases $w<\alpha+g$. The [direct table decoder][direct] reads the nearest signed evaluation word on each block, with any ties, and gives rejection at most $1024(w-\alpha)<2^{-53}$ on the uniform test list. In particular $w\ge\alpha$ here. The [recovery procedure][recovery] gives a satisfying assignment, and the [target construction][target] makes a perfect proof for either verifier and an honest cut for either target problem. Lift the target if required. For bisection the isolated vertices restore balance. The sparse target uses no such vertices. All these steps are deterministic polynomial time with fixed tie-breaking and fixed fields. None requires that independent reductions use the same proof symbols or field.

## Reading just enough of the cubic cut

Here is a check on the strength and limits of that inverse. For **each** variable clique, choose any single old vertex. In its cloud choose any $\lceil J/2^{62}\rceil$ distinct cycles, read one arbitrary node from each, and take the majority. The result is the exact rounded side for that clique. The same procedure supplies the orientation at the anchors. It is sufficient to read these bits of a promised cut without verifying its cost.

To see this, the [old cost estimate][cost] and $w\ge\alpha$ give $p\ge b-gJ/4$ for bisection. With (1) and $b<2^{24}J$ this gives $R<gJ$. For sparse cuts let $e$ be the squared mean of the variable signs. Then
$$
p\ge J(H-g/4-k^2 e/8),\qquad
A\le D(1-e/9+2^{-96}).
$$
Indeed, the two non-auxiliary volumes have product $D(1-e/9)$, and each volume increases by a factor at most $1+2^{-98}$ after adding the auxiliaries. See the [exact volume calculation][vol]. Substituting in (2), the coefficient of $e$ is nonpositive because $H/9\ge 2k^2/9>k^2/8$. Therefore
$$
(1-\tau)R\le J\left(g/2+2H\left((1+2^{-93})(1+2^{-96})-1\right)\right)<7gJ/8.
$$
As $\tau<1/8$, again $R<gJ$. Each sampled error needs its own stray cycle. There are more than $2R$ samples, and $d\ge J$ provides enough cycles. This works even if the sample is chosen after seeing the cut. It does not say that an individual port must be correct.

### Why a constant number of probes cannot recover a specified sign in general

In this stress test the circuit, graph and labels are known, and the only access to the cut is by asking which side contains a chosen node. Consider arbitrarily many primary inputs, no gates and output the first input. Two satisfying assignments can differ at the second input. In their honest proofs the first block component at the [named second-input corner][names] differs. A linear Boolean functional of that component separates them. Thus the **same** parity variable has opposite signs in the two solutions. Fix the same numbering and anchor orientation for both cuts. The [honest proof][honest] has these values before any sampling. The exact list length grows with the input count because each position in the scattered row law is uniform over the variable set, which includes distinct names for these corners.

Let $q=\lfloor J/2^{73}\rfloor$. For either lifted honest cut, force any prescribed set of at most $q$ queried nodes to side zero. Move an equal number of unqueried nodes back to preserve both side sizes. Both honest sides contain far more than $2q$ nodes. At most $2q$ cycles change, fewer than $d/2$, so rounding recovers all original signs. The cost increase is at most $6q$ by cubic degree. The replacements exist since each original honest side has at least $J$ vertices even before lifting.

* For bisection the [affine rows][affine] have weight $390/512$, arity $4\cdot255=1020$ after [scattering][scatter], and right side zero. Each contributes $(1020/2)^2+1020\cdot1019/8$ to the [gadget constant][constant]. The weighted contribution alone exceeds $2^{18}$, so even after flooring $b\ge2^{18}J$. Thus $6q\le 2^{-89}(2b)$.
* A lifted honest sparse cut costs at most $2HJ$ and has $su\ge d^4D$. The same denominator is retained and $6q\le2^{-93}(2HJ)$ because $H\ge2k^2$.

An all-zero transcript of up to $q$ adaptive deterministic queries can therefore come from either qualifying cut. Recovering this prescribed rounded sign requires more than $q$ queries in the worst case, matching the linear dependence on $J$ up to constants. This is a bound for reproducing a sign from the supplied cut. Finding some satisfying input on this family is trivial.

## Reproduction and limits

Use Python 3.10+, elan and the pinned project's Mathlib environment. Set `repo` to the absolute path of the pinned checkout and run from here.

~~~sh
here=$PWD
cd "$repo/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake env sh "$here/replay.sh" "$repo" > "$here/replayed.log"
cmp "$here/replayed.log" "$here/verified.log"
~~~

[extract.sh](extract.sh) takes the cut definition and counting lemmas from the [shared library][shared] and the unchanged graph definitions and selected proofs from [Cubic.lean][links]. It uses smaller imports and omits unrelated declarations. The adapted proofs credit the [upstream source][license]. The [runner](replay.sh) checks [24 axiom reports](expected.log) and the [exact finite test](expected-python.log) against fresh computations. [check.py](check.py) covers both two-vertex simple graphs, $t=0$, all six cycle orders and every cut on the 32 lifted nodes, including all tie choices. It enumerates each 16-node cloud separately, grouping by side size, rounded side and the bits on external ports. Crossing links and denominators are fixed for each pair of groups. Minimizing the cost and the cost minus stray count independently therefore checks the inequalities without iterating over $2^{32}$ pairs.

Lean proves the graph accounting and both inverse statements on arbitrary finite simple graphs under their stated hypotheses. It exhibits a suitable rounding. The argument that either choice in each tie works is given above. The probe disagreement bound in `priced` quantifies over every sampled set and every choice of positions. The [numerical margins and probe costs](Inverse.lean#L261-L346) are conditional arithmetic lemmas. The specialization to the explicit lists, assignment recovery, query argument and running times are written deductions. The check does not rebuild the full reductions or reprove the PCP decoder. See the [combined replay](verified.log).

[finding]: ../../v1-audit/184/Shared.md
[clouds]: ../../graph-cuts/Clouds.md
[second]: ../second185/README.md
[attachments]: ../../graph-cuts/Attachments.md
[decode]: ../decode184/README.md
[direct]: ../decode184/README.md#recovering-a-good-table-directly-from-a-cut
[recovery]: ../decode184/README.md#recovering-the-input-from-a-table
[target]: ../decode184/README.md#building-the-target
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/intro.tex#L12-L30
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Statements.lean#L14-L34
[exports]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Main.lean#L19-L38
[lift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Cubic.lean#L264-L297
[comment]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Cubic.lean#L5-L14
[links]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Cubic.lean#L103-L196
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Cost.lean#L21-L90
[bis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L26-L49
[sparse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L54-L75
[threshold]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/SparsestCut.lean#L78-L92
[vol]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/SparsestCut.lean#L176-L198
[constant]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L5-L14
[affine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L38-L51
[scatter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L118-L132
[names]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/PolyTime.lean#L18-L29
[shared]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs/Defs.lean#L7-L14
[license]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/README.md#L5
[labels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Background/Numbering.lean#L24-L60
[honest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L20-L38
[related]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/intro.tex#L31-L34
