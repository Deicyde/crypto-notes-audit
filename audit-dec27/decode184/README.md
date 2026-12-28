# Notes 184 and 185 · Recovering a witness across the two constructions

**A good proof for either verifier can be converted deterministically in polynomial time into a perfect proof for the other.** The conversion also works starting from a cut meeting either original graph threshold within its published factor. It recovers a satisfying assignment and builds a new proof or cut for the target. A proof and an assignment need never be supplied together.

This qualifies [finding 111](../../v1-audit/184/Shared.md). The [shared-table obstruction](../robust184/README.md), the [failure of a global renaming](../../v1-audit/184/Projection.md) and the [large distance between qualifying cuts](../paired185/README.md) concern reusing symbols or signs. Recovering the assignment can change almost every symbol. [Theorem 8.2][pcp], its [Lean statement][formal] and the [interface used in Note 185][dep] only ask for a suitable proof in the system chosen by that reduction. The two [graph guarantees][graph] likewise use their own output graphs and thresholds.

## Inputs and guarantees

Take the same known NAND circuit in both constructions, with every gate input coming from an earlier gate or a primary input, no primitive constants and an output among its wires. If starting from an acyclic graph, number it in topological order **before** constructing either instance. For existing instances the numberings must implement the same circuit. Use the explicit [printed][printed] or [formal][rows] equations. The paper tests bitness at every corner. Lean gives the two named constants their own constraints, tests bitness directly on inputs and changes the location and form of the output equation. The target uses its own equations, including its own padding. We need the circuit, constructions and coordinate or variable numberings, available when running the [construction][build]. No alignment of the two proofs' positions or of their fields is needed.

* A source table may have rejection **at most** $2^{-52}$ for the [uniform eight-test list][tests], for any fixed $q=\ell^2=4^j$, $j\ge23$. This is before fair-coin sampling.
* The graph result below uses the two explicit reductions before conversion to cubic graphs. It covers legitimate bisections and proper sparse cuts, with the original lists, including multiplicities. Each field is fixed with $j\ge91$. The [paper][field] uses 91. [Lean][actual] chooses a sufficiently large exponent. At $k=5610$ the requirement $k^2(5/2^j)/2\le2^{-64}$ holds from 91 onward and fails at 90.

These results concern the explicit constructions. The existential theorem interfaces alone need not give access to such decoders.

### Why the gate order matters

The [original netlist evaluator][netlist] and [equation selector][rows] both interpret a wire from a gate that has not yet run as zero. This convention agrees internally. Acyclicity by itself would not justify reading the gates in any order.

For one input $x$, list the three gates as $g_0=\operatorname{NAND}(g_2,g_2)$, $g_1=\operatorname{NAND}(x,x)$ and $g_2=\operatorname{NAND}(x,g_1)$, with output $g_0$. In the directed graph $g_2$ is identically one, so the output is always zero. In the listed order both inputs to $g_0$ count as zero, so the output is always one. [Ordering.lean](Ordering.lean) checks the two opposite [CircuitSAT][sat] answers. It also proves for every gate list that replacing those references by literal zero preserves the formal computation. Reordering an existing list can change it. Our example sits outside the common numbering convention of the transfer proof.

## Recovering the input from a table

Let $V$ denote the single-block space, $M=(M_1,M_2,M_3)$ and $v$ the certificate address. The [two decoders][dec] give functions $A$ on $V$ and $G$ on $V^3$. The first component $f_1(M,v)$ differs from $A(M_1)$ on at most a $2^{-17}$ fraction of all positions. The same bound holds for components two and three on the corresponding blocks and for $f_4$ against $\langle v,G(M)\rangle$. The repaired functions have degree at most nine along at least $7/8$ of their respective direction multisets.

This use includes equality at the threshold. In [the proof of soundness][sound], the initially strict hypothesis is used to give each branch rejection at most $2^{-49}$, which still holds. The discrepancy $\Phi_A-\langle Z,G\rangle$ is nonzero with probability at most $2^{-49}+5\cdot 2^{-17}$ by the vanishing test and the five readings. It has degree at most 21 along at least $(7/8)^3-1/8>1/2$ of the directions. If nonzero anywhere it is nonzero on at least $1-42/q$ by [distance][distance], a contradiction. This applies to both arithmetizations since their coefficient degrees are at most three. At Boolean corners $Z=0$, so [restriction][restrict] recovers the original equations. On the named input corners $A$ therefore gives an [accepting assignment][solve].

The algorithm needs only $f_1$ from this point. It never receives $A$, $G$ or a list of good directions.

1. For each first block $x$ take a most frequent value of $f_1$ on its fibre. Call this table $a$. Its error rate $e$ relative to $A$ is at most $2^{-16}$ since a wrong plurality costs at least half a fibre of errors.
2. Simultaneously replace every $a(x)$ by a most frequent [interpolation prediction][rules] from $a(x+t_i h)$, over **all** listed directions $h$ and ordered ten-tuples of distinct nonzero offsets. Count multiplicities and break ties deterministically. Repeat until the number of rounds $R$ satisfies $2^{30R}>|V|$.

Here is why this simpler update works after using the existence part of the [original correction proof][original]. Let $E$ be the present error set. At any point where the updated value is wrong, at least half the predictions are wrong. At most $1/8$ use a direction bad for $A$. For the rest, an erroneous prediction requires an erroneous neighbor. Here $H_V$ is the block direction multiset, including zero directions. Each offset is uniform nonzero independently of $h$. Thus

$$
b(x)=\Pr_{(h,t)\sim H_V\times\mathbb F^\times}[x+th\in E]\ \ge\ (1/2-1/8)/10=3/80
$$

at every output error. The [mixing and bias bounds][bias] give mean $e$ and variance at most $2^{-40}e$ for $b$, since $1/(q-1)\le5/\ell\le2^{-20}$. While $e\le1/160$, the gap $3/80-e$ is at least $1/32$. The new error rate is at most $2^{-30}e$ by the second moment bound. This preserves the premise. After $R$ rounds fewer than one error remains. In particular the recovered $A$ is independent of ties and of which admissible repaired function was used to analyze the procedure.

### Why a fixed number of these rounds can fail

For the actual [Lean naming][names] take $s\ge12$, $2^{s-1}-2$ inputs, no gates and the first input as output. Including the two constant wires gives cube dimension $s$. An accepting proof has value one on the first-input corner $x_0$ in its honest block function.

In the [constructed space][space], the [directions][directions] are scalar multiples of $m$ generators with [count][generator] $s\le m\le\ell^5s$. Around $x_0$ take the ball of at most $r=\lfloor(s-2)/4\rfloor$ such steps. Any sum uses at most $r$ generators, and we can pad the chosen index set to size $r$. Since $s\le8r$,

$$
|B_r|\le\binom mr q^r\le(3mq/r)^r\le(24\ell^5q)^r\le q^{4r}.
$$

The binomial estimate follows from the term of order $r$ in $(1+r/m)^m\le\exp(r)<3^r$. The last inequality uses $\ell\ge24$.

Replace $f_1$ by zero on every fibre in $B_r$, leaving everything else alone. Since $|V|\ge q^s$, the eleven uniform query marginals bound rejection by $11q^{-2}<2^{-52}$. For the first $r$ updates the value at $x_0$ is still zero. After $i$ rounds the whole ball of radius $r-i$ is zero because every prediction there reads only zeros in the preceding ball. This would give a rejecting input. For fixed field $\log |V|=O(s)$, so the worst-case round count of this specific synchronous procedure is of order $s$, logarithmic in the wire count. This does not bound other decoding algorithms.

## Recovering a good table directly from a cut

Use one sign $U(x,p)$ per variable clique, with $x$ a proof position and $p$ a quadratic Boolean function of its symbol. **At each $x$ return the symbol $z$ minimizing Hamming distance to the observed block over both signs of $(-1)^{p(z)}$.** In case of a tie use any fixed choice. The returned table has rejection **less than $2^{-53}$**. No estimation of cube means is part of the algorithm.

**Threshold step.** Set $\alpha=22/512$, $g=2^{-63}$ and let $w$ be the violated fraction of the scattered parity rows. We first need only $w<\alpha+g$. Use the actual [cost][cost], [bisection][bf] and [sparsity][sf] thresholds. In the two graph soundness arguments, unsatisfiability enters the intact-clique estimate only through the lower bound $w\ge\alpha+g$.

* In [Minimum Bisection][bs], a split clique alone exceeds $(1+2^{-89})b$. The anchors are opposite and the variables balanced. If $w\ge\alpha+g$, the cost is at least $b+Jg/4>(1+2^{-89})b$, since $b<2^{24}J$ with $J$ the row count.
* In [Uniform Sparsest Cut][ss], set $T=2k^2+\bar c+\alpha/2+3g/8$ and use the paper's scale $\theta$. The threshold is $(T-g/4)\theta$. A split clique, an auxiliary-only side or joined anchors already implies sparsity at least $T\theta/(1+2^{-96})$. With opposite anchors the same follows if $w\ge\alpha+g$, including for unbalanced cuts. This exceeds the allowed $(1+2^{-93})(T-g/4)\theta$ because $T<2^{27}$ and $(1+2^{-93})(1+2^{-96})(1-2^{-92})<1$.

**Estimating the directly read table.** We include the relevant argument from the [earlier cut analysis](../../v1-audit/185/Optima.md) to isolate what is needed. For a variable $u=(x,p)$ and a random [cube map][cube] $L$, put
$$
D(u,L)=\prod_{\nu\in\mathbb F_2^8\setminus\{0\}}U(u+L\nu),\qquad F(u)=\mathbb E_L D(u,L).
$$
Choose a signed character $B(x,p)=s_x(-1)^{y_x(p)}$ maximizing correlation with $F(x,\cdot)$ in each block. Write $d=\Pr[D(u,L)\ne B(u)]$ for uniform $u$. Let $\beta_0$ be the fraction with $y_x(1)=0$ and $\beta_1$ the fraction with $y_x(1)=1$ but $y_x$ not an evaluation. Write $\beta=\beta_0+\beta_1$. On other blocks read the evaluation symbol from $B$, using any default on the invalid blocks. Let $\rho$ be this auxiliary table's rejection.

The [four tests][four] use [weights][weights] $390,33,88,1$ over 512. Their respective scattered violation rates are at least

$$
d,\quad \beta_0-2d,\quad (1-\beta_0)/4+\beta_1/8-2d,\quad
(\rho-11\beta)/2-22d.
$$

Indeed the affine test's expected parity sign within a block equals $\sum_y\widehat F_x(y)^4$, since [each occurrence gets an independent cube][offset], even when variables repeat. This sum is at most $\max_y|\widehat F_x(y)|$ by Parseval and $|F|\le1$. On $B$ the other three bounds follow from the complement, [product rank][rank] and [trace tests][trace]. In the last test, at least $\rho-11\beta$ of the underlying constraints fail with all blocks valid, before the independent trace scalar is drawn. Replacing $B$ by $D$ costs at most $d$ per occurrence by uniform marginals. Consequently
$$
1024(w-\alpha)\ge\rho+252d+11\beta.
$$

The full cube product $U(u)D(u,L)$ is unchanged on translating the origin by $L\nu$ for fixed nonzero $\nu$, even with repetitions. At either origin this product agrees with $R(u)=U(u)B(u)$ evaluated there except with probability $d$. Thus
$$
1-4d\le\mathbb E[R(u)R(u+L\nu)]\le(\mathbb ER)^2+\eta\operatorname{Var}(R),
$$
using the [cube bias][cubeLean] $\eta=5/\sqrt q<1/2$. Hence $\operatorname{Var}(R)\le8d$. Up to one global sign, $U$ differs from $B$ on at most $(1-|\mathbb ER|)/2\le4d$ of variables.

Different symbols have signed evaluation words at distance exactly $1/2$ for either choice of signs. Translation by a linear function separating the symbols pairs agreements with disagreements. On any valid block where the direct rule returns a different symbol, at least $1/4$ of the observed signs must therefore be wrong relative to the oriented $B$. This costs at most $16d$ of the blocks. The direct table's rejection is at most
$$
\rho+11(\beta+16d)\le1024(w-\alpha)<1024g=2^{-53}.
$$
This part uses no equality claim about the graph optima.

## Building the target

Re-evaluate the circuit on the recovered inputs. Use the target's own assignment to constants and Boolean padding, then its minor extension $A_0$. To compute a target certificate introduce one unknown vector $G(M)$ at each triple. Impose $\langle Z(M),G(M)\rangle=\Phi_{A_0}(M)$ everywhere and degree at most nine for $G$ on every listed triple direction. The latter is linear, by imposing all ten-point interpolation identities at all targets. On a nonzero line these force the polynomial through any ten distinct points to agree at every other point. The zero direction is automatic.

[Printed completeness][printedhonest] and [formal completeness][honest] ensure consistency in the respective systems. Gaussian elimination with deterministic pivot choices supplies a solution. The first three coordinates use $A_0$, and the fourth is $\langle v,G(M)\rangle$. This gives a perfect proof of degree at most ten. For a target graph use its own honest evaluation signs, [cube recovery][cubeLean], opposite anchors and individually cheapest auxiliary placements. The original graph completeness proofs give the required thresholds, with isolated vertices used for balance in Minimum Bisection.

All spaces, samples of rules and explicit lists used here have polynomial cardinality for a fixed field. The number of symbols and quadratic functions per block is constant in circuit size. Even full enumeration and linear elimination take polynomial time, with very large constants. This procedure makes no claim about unlabelled graphs, arbitrary systems satisfying only the abstract interfaces, or preservation of a particular proof's unused padding.

## Checks

With Python 3.10+, elan, Lean 4.34.1 and the project's Mathlib dependencies, set `repo` to the absolute path of the pinned checkout and run from here.

~~~sh
here=$PWD
cd "$repo/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake env sh "$here/replay.sh" "$repo" > "$here/replayed.log"
cmp "$here/replayed.log" "$here/verified.log"
~~~

The [replay script](replay.sh) checks [24 Lean axiom reports](expected.log) and the [exact finite tests](check.log) in a fresh directory. See [the combined transcript](verified.log).

* [Ordering.lean](Ordering.lean) uses [verbatim source excerpts](extract.sh) of the wire types, gate evaluator, satisfiability predicate and selector, with smaller Mathlib imports, under the [CC0 license][license].

* [Recovery.lean](Recovery.lean) implements plurality, proves the vote charge and the contraction given the cleared second moment and local prediction conditions, and proves convergence. It also checks the propagation of a planted value under zero-preserving rules and its numerical rejection bound given the ball size.
* [Cuts.lean](Cuts.lean) checks the graph margins, weighted inequality, orientation, finite Hamming bound and final direct rejection estimate from their stated hypotheses.
* [check.py](check.py) exercises all 3,003 interpolation subsets on a line over the field of order 16, all 240 single-symbol corruptions of one degree-nine word, and two certificate systems on the [diagonal slice](../common184/README.md). It checks all 65,536 possible observed blocks in a two-bit model and exact inequalities at the original field sizes. The small fields and blocks test the algebra only.

The recovery and cut checks use Std. The function-space and probability arguments, graph interpretation, general solver and polynomial running time are written proofs. This package does not rebuild the upstream developments.

[pcp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L9-L18
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Statements.lean#L22-L40
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Statements.lean#L14-L34
[dep]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/PCP.lean#L22-L43
[tests]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L38-L51
[printed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L22-L36
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Equations.lean#L35-L58
[build]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Construction.lean#L56-L84
[dec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Decoding.lean#L69-L105
[sound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Soundness.lean#L24-L91
[distance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/lowdegree.tex#L7-L16
[restrict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Identity.lean#L88-L94
[solve]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Equations.lean#L106-L131
[rules]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/lowdegree.tex#L18-L24
[bias]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/directions.tex#L36-L56
[original]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/lowdegree.tex#L41-L72
[generator]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Curve/Code.lean#L43-L46
[space]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Construction.lean#L36-L54
[directions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Minors/Space.lean#L51-L56
[names]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/PolyTime.lean#L18-L28
[honest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Identity.lean#L120-L143
[printedhonest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L53-L63
[field]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L126-L144
[actual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity.lean#L53-L79
[bs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L26-L49
[ss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L54-L75
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Cost.lean#L20-L26
[bf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Bisection.lean#L19-L24
[sf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/SparsestCut.lean#L78-L85
[four]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L38-L51
[weights]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/First.lean#L65-L105
[cube]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L95-L124
[offset]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/Scattering.lean#L17-L26
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L23-L35
[trace]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L76-L91
[cubeLean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/Cubes.lean#L95-L110

[netlist]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Netlist.lean#L15-L43
[sat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Satisfiability.lean#L18-L19
[license]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/README.md#L5
