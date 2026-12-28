# Note 185 · Does finding 111 change the graph or only its description?

**It changes the graph and the exact optimum.** On a circuit that simply returns its one input, the two constructions can give different numbers of vertices even with the same field, variable set, row count and choice of clique endpoints. More importantly, take the optimal bisection given by the constant printed proof. Any cut in the Lean construction meeting the bisection guarantee disagrees with it on almost half the variable cliques, even allowing a swap of the two sides.

The [Lean overview][readme] compares graph builders. Its description in terms of clique endpoints works **for the same list of parity equations**, as in the [earlier check](../../graph-cuts/Attachments.md). It cannot be extended to the whole map starting at a circuit. The [two headline theorems][intro] still hold up under this comparison. Each algorithm computes its own threshold from the list it actually uses. Neither takes the other algorithm's proof, cut or threshold as input.

## Fix everything except the equations

Use the [one-input example](../184/Projection.md) and the [common coordinates](../184/Shared.md) of the appendix construction. Take $s=2$, $q=4^{91}=2^{182}$ and $t=1/q$. This is the [printed field][scatter] and a [checked specialization][size] of the Lean construction. The [general existence proof][exist] need not select exactly this exponent. Compare the exact uniform constraint lists used by [Note 185][pcp], before any conversion to fair coins.

Choose the same three slots for the [printed vanishing equation][paper] as in [Lean][vanish]. They hold the left side $\Phi$, the negative fourth coordinate at the shifted point and the fourth coordinate at the original point. The [other eight slots][slots] hold zero. We examine grouping the two contributions at the original point separately below. In the other seven tests the nonzero-slot laws can be matched. Locations of zero padding have no effect on the counts.

Each of the three blocks ranges over all symmetric two-by-two matrices, as [proved here](../184/Projection.md). With diagonal $x,y$ and off-diagonal $z$ the four principal minors are $1,x,y,d$ with $d=xy+z^2$. The last three are independent uniform elements because squaring permutes the field. The extensions of the four corner indicators, up to ordering, are

$$
(1+x+y+d,\ x+d,\ y+d,\ d).
$$

These are uniform on the hyperplane with coordinate sum one. In particular any three coordinates are independent and uniform. Let $X,Y,Z$ be the three independent vectors so obtained. Indicator extensions on triples are products of the corresponding entries, by factorization of the minors.

Write $i$ for the input and output name, $b,c$ for the two extra names used for zero and one in Lean and $p\ne i$ for any printed output helper. Put

$$
T=\sum_r X_rY_rZ_r,\quad I=X_iY_iZ_i,\quad B=X_bY_bZ_b,\quad C=X_cY_cZ_c,\quad
O=X_iY_pZ_i,\quad R=X_iY_bZ_c.
$$

For symbol $(u,v,w,z_4)$ the [printed equations][paper] and the [formal equations][formal] respectively give

$$
\Phi_P=Tuv+(T+O)w+O,\qquad
\Phi_L=Iuv+Ru+(I+B+C)w+C+R.
$$

The first tests bitness at all four names. The second tests bitness at the input, enforces the two constants and reads the output at the first coordinate of the triple $(i,b,c)$. All signs are in characteristic two.

## Which rows acquire an extra vertex?

In the [parity generator][parity] the constraint test has weight $1/512$, and vanishing has weight $1/8$ within that test. [Lean uses the same correction][correction]. The right side $a$ is the parity of the number of slots whose polynomial, multiplied by a uniform scalar $\lambda$ and traced, is identically zero as a function of the symbol. Scattering preserves $a$ and gives these rows length $22\cdot255=5610$.

At $\lambda=0$ all eleven corrections are one on both sides. Fix any nonzero $\lambda$. The two fourth-coordinate traces are nonzero functions, and eight zero pads cancel. Thus $a=1$ precisely when the trace of $\lambda\Phi$ is identically zero. A nonconstant polynomial of either displayed form takes every field value by fixing all but one variable suitably. The trace pairing is nondegenerate. The respective events, with probabilities $P,L$, are therefore

$$
P:\ T=O=0,\qquad L:\ I=R=0,\ B=C,\ \operatorname{Tr}(\lambda C)=0.
$$

**Formal count.** Put $p_j=1-(1-t)^j$. Conditional on $X_i=0$, $B,C$ are independent products of three field elements. Each vanishes with probability $p_3$ and otherwise is uniform on nonzero values. Exactly $q/2-1$ nonzero values have zero trace after multiplication. Conditional on $X_i\ne0$, we need $Y_i Z_i=0$ independently of the other tests. We also need $Y_b=0$ or $Z_c=0$, either of which forces both products to vanish once equality is imposed. The two cases each have probability $t p_3$ and intersect with probability $t^2$. Hence

$$
L=t\left[p_3^2+(q/2-1)\left(\frac{1-p_3}{q-1}\right)^2\right]+(1-t)p_2(2t p_3-t^2).
$$

**Printed count.** For a sum-one vector supported on $r$ allowed names the chance that $j$ specified allowed coordinates are all nonzero is
$u(r,j)=(1-t)^j-\mathbf{1}_{j=r}(-t)^j$. This is inclusion-exclusion, omitting the impossible all-zero vector when all names are specified. For two independent such vectors, with $r,s$ allowed names and $c$ tested common names, set

$$
D(r,s,c)=\sum_{j=0}^c(-1)^j\binom cj u(r,j)u(s,j),\qquad H(r,s,c)=t+(1-t)D(r,s,c).
$$

Here $D$ is the probability that all tested pairwise products vanish. In each use below, at least one product is forced zero among the names allowed for the third vector. If all products there vanish then $T=0$. Otherwise its coefficient vector is nonconstant, so averaging the third vector gives probability $t$ of zero. This proves the expression for $H$.

Apply inclusion-exclusion to $X_i=0,Y_p=0,Z_i=0$. With one coordinate forced zero, average either unrestricted block. With two zeros, average the remaining unrestricted block, distinguishing a shared missing name from two different ones. With three zeros, average $Y$ on its three allowed names. Only the two names other than $i,p$ need testing. This gives

$$
P=3t H(3,4,3)-t^2\big(H(3,3,3)+2H(3,3,2)\big)+t^3H(3,3,2).
$$

## Effect on the output

The excess fraction of rows with $a=1$ in the printed construction is

$$
\Delta=\frac{(1-t)(P-L)}{4096}
=\frac{t^2(1-t)^2}{8192}(5-33t+71t^2-65t^3+22t^4+2t^5).
$$

The last parenthesis is between 4 and 6 for $0<t\le1/64$. Consequently $1/(4096q^2)<\Delta<1/(1024q^2)$. In lowest terms its denominator is $4096q^9$. Indeed the degree-nine coefficient is $1/4096$, and after multiplication by $4096q^9$ all lower terms are even integers since $4$ divides $q$.

Take exact listings with the same length $J$. This is always possible by repeating each list by the length of the other, preserving the law and polynomial time. Then $h=J\Delta$ is a positive integer. In particular $2^{1650}$ divides $J$ and $h>q^7=2^{1274}$. The enormous absolute difference comes from exact listing. Its relative size is tiny.

* The [gadget][gadget] for an even length $n$ has $n/2+a$ auxiliaries of degree $2n$. This is also the [formal count][network]. The printed [bisection graph][bisect] has $h$ more auxiliaries and $h$ more isolates. The printed [sparsity graph][sparse] has $h$ more vertices when $J$ includes its prescribed copies.
* Unequal lengths cannot restore isomorphism either. Exactly $3mB_0$ vertices have degree above $2k$ for $k=5610$, where $m$ is the common variable count and $B_0=k^2J$ or $2^{110}J$ respectively. These are precisely the variable and anchor cliques. Thus the degree sequence already determines $J$ at fixed $m$.
* The [gadget constant][cost] is $c_{n,a}=(3n^2-n)/8+a(n-1)/2$. Write $H_0=\bar c+11/512$ and $g=2^{-63}$. By the [exact optimum calculation](Optima.md), on this satisfiable input the minimum bisection costs $JH_0$ and the threshold is $\lfloor J(H_0+g/8)\rfloor$. Both increase by **exactly $5609h/2$** at common length. The shift is integral since it is a difference of two optimal cut sizes. Per row the shift is below $3/q^2$, far inside the slack $g/8$.

## Do the same cuts still work?

Take the printed optimal bisection arising from the constant proof $(1,1,1,0)$. Its variable signs in every position block are the same evaluation character. Keep these variables fixed in the formal graph and choose all auxiliary and filler vertices optimally. The exact cost **above the formal optimum**, per row, is

$$
\frac{(1-t)^3}{16384}.
$$

Indeed the [formal verifier rejects the constant proof](../184/Projection.md) with probability $(1-t)^3/8$. The constraint row is selected with probability $1/512$ and detects a failed constraint with probability $1/2$ by the trace pairing. All other violation rates stay at their honest values. The [cube identity][cube] is exact for a constant table. Each pair term in the [gadget formula][gadget] averages to zero by the independent quadratic masks for distinct positions, as in [the optimum calculation](Optima.md). The gadget charges half the excess violation rate. This exceeds the allowed excess even at the full approximation factor by a factor greater than $2^{48}$, using $H_{0,L}<2^{24}$.

There is also a lower bound on how many variables must move. In the formal graph take **any** bisection within $1+2^{-89}$ of its threshold. Identify variables by position and quadratic function. The [cut estimate](Optima.md) supplies a decoded table with rejection $\rho$, invalid fraction $\beta$ and error $d$ satisfying

$$
\rho/2048+d/10+\beta/200<g/2.
$$

For the actual variable signs $A$ and the decoded signed characters $B'$, the same estimate gives $\operatorname{Var}(AB')\le8d$. Thus up to one global sign, $A$ differs from $B'$ on at most $4d$ of variables, using $1-|\mathbb E AB'|\le1-(\mathbb E AB')^2$. By [the projection bound](../184/Projection.md), fewer than $2^{-43}$ of the decoded symbols equal the fixed printed symbol. On each valid block with a different symbol, the two evaluation characters disagree on exactly half the variables for either sign, since a linear function separates the symbols. The fraction of opposite variable cliques, even after swapping sides, is at least

$$
(1-\beta-2^{-43})/2-4d>1/2-2^{-43}.
$$

So even a near-optimal formal cut cannot keep this printed assignment to the variable cliques. This argument compares the common variables, without matching auxiliary vertices.

## What if a repeated point is grouped?

The displayed printed test also admits two active slots, combining $\Phi+z_4$ at the original point and using $-z_4$ at the shifted point. This leaves the acceptance of every proof unchanged. Now $a=1$ on every vanishing row, because there are nine zero pads and either both active traces or neither are zero functions. Compared with the formal three-slot construction the cost increase per row becomes

$$
\frac{5609}{8192}(1-t)(1-L)\in(0.68,0.69).
$$

In that variant, applying the formal threshold to the printed graph would classify this satisfiable input on the wrong side of the full gap. Indeed $H_{0,L}<2^{24}$, so the extra allowance per row even at factor $1+2^{-89}$ is at most $g/8+(2^{24}+1)2^{-89}<0.68$. **This cross-use does not occur upstream.** The [interface][pcp] allows either presentation and the [proof chain][chain] uses the corresponding system throughout. The three-slot comparison above separates the constructions without relying on this choice. All graph claims here precede any conversion to cubic graphs.

## Reproduction and limits

[Python](counts.py) evaluates the trace functions for all block triples over the fields of size two and four, every nonzero scalar and all three choices of helper. It checks the rational formulas at four exponents including 91 and the gadget counts at all three arities. The small fields only test the polynomial calculation. [Lean](Counts.lean) checks the factorization, the polynomial bounds and the threshold difference inequality from the count assumptions. The probability and cut arguments are written deductions. We did not enumerate the full graphs or rebuild the upstream development. With Lean 4.34.1 and Mathlib available, compare with the [frequency log](frequency.log) and [Lean log](Counts.log).

~~~sh
set -eo pipefail
python3 -B counts.py | diff -u frequency.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Counts.lean | diff -u Counts.log -
~~~

[readme]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/README.md#L32-L38
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/intro.tex#L10-L29
[pcp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/pcp.tex#L22-L35
[scatter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L121-L132
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Sanity.lean#L144-L150
[exist]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity.lean#L54-L79
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L22-L51
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Equations.lean#L47-L58
[vanish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Tests.lean#L55-L71
[slots]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Constraints.lean#L35-L48
[parity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L40-L51
[correction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/First.lean#L49-L104
[cube]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L101-L116
[gadget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L5-L13
[network]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Network.lean#L20-L49
[bisect]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L26-L49
[sparse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L53-L61
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Cost.lean#L21-L32
[chain]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Main.lean#L19-L28
