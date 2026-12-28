# Note 185 · Can the scattered signs buy a cheaper cut?

**No. On every satisfiable input, the honest cost is the exact optimum in both original graph constructions. On these inputs every optimal Uniform Sparsest Cut is a bisection.** In both problems each such optimum gives an assignment satisfying every constraint of the original PCP. This last claim allows a different sign at each PCP point.

The concern in [finding 48][repeat] is real for individual rows. Repeated occurrences of a variable get independent cubes, whereas a fixed value for that variable cannot give independent answers. Also, a slight increase in violated equations might buy a larger saving on separated pairs. The [previous bounds](README.md) leave room for both effects. We can exclude them together, down to a single edge.

This uses the [actual generator and its exact listing][generator], with the original [four tests][tests]. It requires no extra promise about repeated points, no change in weights and no deletion of rows. The conclusion need not hold for every system meeting the abstract [encoding specification][interface].

## Reading a proof from a cut

Write $A(x,p)\in\{1,-1\}$ for the variable signs. Put $u=(x,p)$ and, using the [linear cube map][cube], define

$$
G(u,L)=\prod_{\nu\ne0}A(u+L\nu),\qquad F(u)=\mathbb E_L G(u,L).
$$

Each old occurrence has a fresh $L$, [including repeats][fresh]. Thus conditional on an old row, its parity sign has mean equal to the product of the $F$ values **with multiplicity**. There is no need to round to an assignment before scattering.

For each $x$ choose a signed character $B(x,p)=s_x(-1)^{y_x(p)}$ maximizing correlation with $F(x,\cdot)$. Let $d=\Pr[G(u,L)\ne B(u)]$ for uniform $u$. Call a block invalid if $y_x$ is not evaluation at any symbol. Write $\beta$ for the invalid fraction. Decode $f(x)$ from the evaluation on each valid block, using any default otherwise. Let $\rho$ be the fraction of [PCP constraints][pcp] violated by this particular $f$.

* **Affine test.** In block $x$, its expected parity sign is $\sum_y\widehat F_x(y)^4$ by expanding on the four positions. This is at most $\max_y|\widehat F_x(y)|$ since $\sum_y\widehat F_x(y)^2=\mathbb E F_x^2\le1$. Thus its violation rate is at least $d$. The argument in [Lemma 7.4][affine] works for this real-valued mean.
* **Complement and product tests.** On $B$ their combined weighted cost is at least $22+11\beta$ by the [rank test][rank]. Each violation probability can drop by at most $2d$ on replacing $B$ by $G$, by uniform one-position marginals.
* **Constraint test.** On $B$, if $f$ fails the constraint and all its blocks are valid, [the trace test][trace] rejects with probability $1/2$. This event before choosing the scalar has probability at least $\rho-11\beta$. The additional loss on replacing $B$ by $G$ is at most $22d$.

With $v$ the scattered violation fraction, [the actual weights][weights] therefore give

$$
512v\ \ge\ 22+\rho/2+126d+11\beta/2.
$$

This removes the [collision allowance][collision] completely. In particular $v\ge22/512+2^{-62}$ on every no-instance.

## Why the pair saving cannot cancel the penalty

Let $R=AB$. The full cube product $A(u)G(u,L)$ is unchanged by moving its origin to $u+L\nu$ for any fixed nonzero corner $\nu$. This simply permutes the 256 factors, even when some coincide. At either origin the product agrees with $R$ except with probability $d$, because a translated uniform origin stays uniform given $L$. Hence

$$
1-4d\le\mathbb E[R(u)R(u+L\nu)]
\le(\mathbb E R)^2+\eta\,\mathrm{Var}(R).
$$

The second inequality is the [single-step bias bound][mix] applied after centering. It follows that $\mathrm{Var}(R)\le4d/(1-\eta)$. Let $a(x)=\mathbb E_p A(x,p)$ and $\mu=\mathbb E A$. On a valid block $B$ has mean zero by shifting $p$ by the constant one. Thus $a(x)=\mathbb E_p[B(x,p)(R(x,p)-\mathbb ER)]$ there. Cauchy–Schwarz, and the trivial bound on invalid blocks, give

$$
\mathbb E_x a(x)^2\le\beta+4d/(1-\eta).
$$

Two distinct replacement positions have independent uniform quadratic coordinates conditional on their original row and field steps. Within one cube this uses linear independence of two distinct nonzero binary vectors. Across cubes it uses independence of the masks. Consequently their expected sign product is the corresponding expectation of $a(x)a(x')$. Within a slot the difference is one biased step from a uniform point. Across slots the steps are independent with uniform starting marginals. Applying the [two cases of the mixing proof][mix] to $a-\mu$ gives the upper bounds $\mu^2+\eta\,\mathrm{Var}(a)$ and $\mu^2+\eta^2\,\mathrm{Var}(a)$, respectively, conditional on the test type.

Let $J$ count rows with multiplicity, $P=\frac14\mathbb E\binom n2=58529385/512$ for scattered row length $n$, and $H_0=\bar c+11/512$ in the [gadget notation][cost]. Summing over positions **before** averaging gives the following bound on the minimized gadget cost for separated anchors.

$$
\frac{\Psi(A)}J\ \ge\ H_0+\frac{\rho}{2048}+\frac d{10}+\frac{\beta}{200}-P\mu^2.
$$

Indeed $P\eta\le k^2\eta/8\le g/8$ and $\eta<1/2$, with $k=5610,\ g=2^{-63}$ at [the chosen field size][size]. The discarded pair term is at most $(g/8)(\beta+8d)$ in addition to $P\mu^2$.

## Exact optima

**Minimum Bisection.** The [clique sizes][bisect] force opposite anchors and $\mu=0$ unless a clique splits. A split costs at least $k^2J-1$, above $J(H_0+1)$ since $H_0\le k(k/2+1)+1$ by [the gadget formula][cost], which gives $c_{n,a}=(3n^2-n)/8+a(n-1)/2$. Thus every bisection costs at least $JH_0$ on a yes-instance and $J(H_0+g)$ on a no-instance. On a yes-instance the honest assignment attains $JH_0$ by [cube recovery][honest], the exact product-test rate and zero block means. Opposite fillers balance the auxiliaries.

**Uniform Sparsest Cut.** Here $J$ includes the [extra copies][copies]. Write $m$ for the even variable count, $B_0=2^{110}J$ for the variable clique size, $h$ for the number of auxiliaries and $T=3mB_0+h$ for the total vertex count. Put $C=2k^2+H_0$ and $e=0$ on yes-instances or $g$ on no-instances. We claim sparsity at least

$$
\frac{4J}{T^2}(C+e).
$$

A split clique costs at least $B_0-1>(C+e)J$. If both anchors stay together and no clique splits, a side of size $z$ without anchors costs at least $4k^2Jz/(mB_0)$ by [counting new edges and auxiliary edges][same]. This gives sparsity at least $(4J/T^2)3k^2$, strictly larger.

With opposite anchors, the numerator is at least $J(C+e-P\mu^2)$. If $\mu\ne0$, then $m|\mu|\ge2$ and the side-size difference is at least $mB_0|\mu|-h>T|\mu|/4$ since [the construction][sparse] gives $h/B_0\le2^{-98}$. The denominator is at most $(T^2/4)(1-\mu^2/16)$. Since $16P<2k^2$, every such cut strictly exceeds the claimed bound. For $\mu=0$ equality requires equal total side sizes as well.

**Attaining equality.** In every test translate each independently sampled base polynomial by the constant one. The fourth affine entry also shifts by one. Keep the scattering offsets fixed. This preserves row length and right side and flips every honest bit. Hence rows of weight $w$ and $n-w$ occur equally often for each length and right side. Reflecting auxiliary index $i$ to $n-i$ exchanges the two placement costs. The numbers forced to each side by strict preference are equal. The total number of auxiliaries is even because every row was repeated $m$ times. Split the tied ones equally. The honest cut now attains $4JC/T^2$ exactly.

In either problem equality on a yes-instance forces $\rho=d=\beta=0$ and individually cheapest auxiliaries. Taking all cube offsets zero, an outcome of positive probability, gives $G=A$ since 255 is odd. Thus $A=B$ everywhere, and the decoded $f$ satisfies every constraint. This does not assert that every optimal proof has the low degree of the supplied honest witness.

## Check against the published thresholds

The [original bisection threshold][bound] and the [sparsity threshold][sparse] are $\lfloor J(H_0+g/8)\rfloor$ and $4J(C+g/8)/(3mB_0)^2$. Even a cut costing up to the corresponding [headline factor][main] times this threshold gives a proof violating **less than half** the [no-instance gap][gap].

To see this, divide bisection cost by $J$ or multiply sparsity by $T^2/(4J)$. Write $D=H_0$ or $C$, respectively. For the two objectives the normalized upper bounds are

$$
(1+2^{-89})(H_0+g/8),\qquad
(1+2^{-93})(1+2^{-99})^2(C+g/8).
$$

Here we dropped the floor and used $T/(3mB_0)\le 1+2^{-99}$. Each bound is strictly below $D+g/2$, by substituting $k(k/2+1)+2$ for $H_0$ in the excess above $D$. This excludes clique splits and anchors on the same side. For the remaining cuts the normalized lower bound is $D+\rho/2048+d/10+\beta/200$. In the sparsity case dividing by $1-\mu^2/16$ compensates for the entire subtraction of $P\mu^2$ because $16P<C$. Hence $\rho<2048g/2=2^{-53}$. The no-instance gap is $2^{-52}$. Both headline claims survive. This comparison concerns the two original graph constructions, before any conversion to cubic graphs.

Run `python3 -B signs.py | diff -u signs.log -`. The [checker](signs.py) uses exact fractions for the full numerical comparisons and all 14,286 reflected weight and right-side cases. Separately it tests [all 256 sign tables](signs.log) in a small model with binary locations, the four functions on one bit, 80 equally counted maps from a binary plane and eleven slots querying the same location. The first ten constraint polynomials return the symbol, the eleventh a fixed bit. The two possible bits give minimum weighted violation costs of 22 and 22.5. This model exercises the identities, including collisions and nonzero bias. The full-size argument uses the cited upstream PCP and bias bounds.

[Penalty.lean](Penalty.lean) checks the arithmetic of the variance bound, the four-test inequality, the net penalty and the strict comparison for unequal variable counts, over rational numbers given the displayed hypotheses. Run `lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false Penalty.lean` with the matching Mathlib available and compare with [Penalty.log](Penalty.log). The probabilistic arguments, translation into these inequalities and graph conclusions are written proofs. No upstream Lean build was run.

[repeat]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/theorem-impact/185/README.md#L1-L12
[generator]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity.lean#L54-L78
[interface]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Equations.lean#L72-L84
[tests]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L40-L51
[cube]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/Cubes.lean#L60-L77
[fresh]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/Scattering.lean#L22-L32
[pcp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/pcp.tex#L22-L35
[affine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L80-L90
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/FirstGap.lean#L71-L89
[trace]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/FirstGap.lean#L96-L123
[weights]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/First.lean#L90-L104
[collision]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/Scattering.lean#L43-L59
[mix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L116-L142
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L5-L15
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L128-L132
[bisect]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L27-L39
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L41-L45
[honest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity.lean#L35-L44
[copies]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/SparsestCut.lean#L221-L238
[same]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/SparsestCut.lean#L157-L174
[sparse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L54-L69
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Statements.lean#L14-L44
[gap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/pcp.tex#L29-L34
