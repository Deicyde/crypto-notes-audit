# Note 185 · Reading the threshold and field size from the graph

**The unlabelled degrees determine both reduction thresholds, given the respective graph.** Two degree counts suffice for Minimum Bisection. For Uniform Sparsest Cut, also count the vertices above degree 11220. This works on satisfiable and unsatisfiable inputs of the concrete four-test generator. It does not use the previous exact-optimum argument.

The same two low-degree counts reveal a second fact. In the three-slot presentation of the vanishing test they determine the field size used by the concrete verifiers of Note 184. On the [one-input example][projection] with two-dimensional blocks, their ratio even distinguishes the printed and formal recipes **without aligning the field, variable count, list length or clique endpoints**. This checks the [earlier comparison][previous] against the freedom in [Lean's choice of exponent][exponent].

These are facts about the reductions before conversion to cubic graphs. They are not required by the [existential hardness theorems][statements]. In particular, [Note 185's PCP interface][pcp] does not specify the eight-test implementation. A different system satisfying that interface can have a different degree profile.

## Recovering the thresholds

Let $J$ be the row count, including [the extra repetitions][copies] for sparsest cut. The [first parity system][first] has weights $390,33,88,1$ out of 512. [Scattering][scatter] multiplies the arity by 255 and keeps the right side. The [listing][listing] realizes this law exactly, including multiplicities. Only the fourth kind has length 5610, so $M=J/512$ is an integer. Let $u$ count its rows with right side one.

| Row kind | Length $n$ | Right side | Number |
|---|---:|---:|---:|
| Affine | 1020 | 0 | $390M$ |
| Complement | 510 | 1 | $33M$ |
| Product | 510 | 0 | $88M$ |
| Constraint | 5610 | 0 | $M-u$ |
| Constraint | 5610 | 1 | $u$ |

The [gadget][gadget] for even $n$ and bit $a$ has $n/2+a$ auxiliary vertices, each of degree $2n$. There are $n$ edges to variables, counting every occurrence, and $n$ to anchors. This is also true with the [formal edge multiplicities][network] and [clique expansion][cliques]. Even repeated variables give distinct edges at an auxiliary. Every vertex in a variable or anchor clique has degree greater than $2\cdot5610$ from internal edges alone. Isolated vertices have degree zero.

Thus for $A$ vertices of degree 2040 and $C$ vertices of degree 11220,

$$
A=390\cdot510\,M,\qquad C=2805M+u .
$$

In particular the graph gives $M,u$ exactly. The bit $a$ enters [the gadget constant][constant] as $8c_{n,a}=3n^2-n+4a(n-1)$. With $H_0=\bar c+11/512$, summing the table yields

$$
8JH_0=1405702756M+22436u,\qquad
2JH_0=335692444M+5609C.
$$

Define $D=(335692444M+5609C)/2 + M/2^{57}$. The second term is $Jg/8$ for $g=2^{-63}$. By [the cost definition][cost] and the two threshold formulas, the graph determines

* [the bisection threshold][bisect] $\lfloor D\rfloor$,
* [the sparsity threshold][sparse] $4(2\cdot5610^2J+D)/H^2$, where $H$ counts all vertices of degree above 11220. These vertices are exactly the three groups of large cliques, so $H$ equals three times the variable count times the variable clique size. The auxiliaries stay out of this denominator.

The graph alone does not certify that $JH_0$ is attainable. On the satisfiable inputs covered by the [separate optimality proof][opt] it is the exact minimum bisection cost. Here it follows that $C$ is even. At fixed $J$, if two such graphs differ by $h$ in their degree-11220 counts, their optima and bisection thresholds differ by $5609h/2$, with no rounding error. In the [earlier comparison][previous], $h=J\Delta$ and the reduced denominator of $\Delta$ is $4096q^9$. Since $h$ must be even, the common listing length is in fact divisible by $8192q^9$. This is a necessary divisibility condition, with no claim of minimal length.

## Reading the field size

Use the [printed eight tests][printed] or the [formal tests][formal], each with its usual ungrouped slots, including a separate slot for each of the three vanishing terms. Keep the zero pads. The [correction bit][first] is the parity of the number of slots that become identically zero functions after multiplying by the same uniform scalar and tracing to the binary field. A zero scalar makes all eleven slots zero. For a nonzero scalar the trace pairing makes any nonzero scalar multiple of a symbol coordinate a nonzero function.

| Test | Number of tests | Active slots | Correction at nonzero scalar |
|---|---:|---:|---:|
| Consistency | 3 | 2 | 1 |
| Homogeneity | 1 | 2 | 1 |
| Additivity | 1 | 3 | 0 |
| Degree | 2 | 11 | 0 |
| Vanishing | 1 | 3 before any zero left side | 1 precisely when the traced left side is identically zero |

The [interpolation coefficients][offsets] are nonzero because the offsets are distinct and nonzero. In the Lagrange product evaluated at zero, neither any numerator nor any denominator vanishes. Slot counts are taken [before grouping coincident positions][slots]. This matters even if the sampled direction is zero.

Let $q=4^j$ and let $R$ be the number of possible triples of matrix blocks. Let $f$ count pairs of a **nonzero** scalar and a triple for which the traced left side is the zero function of the symbol. This event is independent of the certificate-vector coordinate of a place. Put $r=u/M$, obtainable from the ratio $C/A$ alone. Counting the table gives

$$
r=\frac1q+\frac{q-1}{q}\frac48+\frac{f}{8qR},
\qquad q(8r-4)=4+f/R .
$$

In both concrete constructions the coefficient of the third symbol coordinate in the left side is nonzero somewhere. In print it is one at a bit equation. In Lean it is minus one at a [dedicated constant equation][equations]. The [extension agrees at corners][identity] and has [degree at most three][minors] along every triple direction. The other terms omit that coordinate. Wherever the coefficient is nonzero the value varies over the entire field as this coordinate varies, precluding the zero trace function. By the [distance bound][distance] the event has probability at most $6/q$ for any nonzero scalar. Thus $q f\le6(q-1)R$ and

$$
4\ \le\ q(8r-4)\ <\ 10 .
$$

Two different powers of four cannot both satisfy these inequalities for the same $r$, since the larger is at least four times the smaller. This gives the field size without a promise that the two reductions chose the same exponent. An alternative [two-slot grouping][previous] gives $r\ge5/8$, outside these intervals for $q\ge 10$.

## Distinguishing the two constructions at the same field size

Specialize to the circuit returning its only input. Use cube dimension two on both sides, as in [the projection calculation][projection]. Each block's four corner indicators are uniform with sum one, so any three entries are independent uniform field elements and $R=q^9$. Write $X,Y,Z$ for the three blocks of indicators. Use $i$ for the input, $b,c$ for the formal constants and $p\ne i$ for the printed helper. We can separate the two rates without the full inclusion-exclusion polynomial in [the earlier count][previous].

**Printed lower bound.** For a fixed nonzero scalar the event is $\sum_j X_jY_jZ_j=0$ and $X_iY_pZ_i=0$. Restrict to $X_i=0$, with probability $1/q$. The linear form in $Z$ now has at least one zero coefficient. Either all its coefficients vanish, or it is nonconstant on the sum-one hyperplane. Its conditional probability of zero is at least $1/q$. Therefore $f_P\ge(q-1)q^7$.

**Formal upper bound.** Write $t=1/q$, $B=X_bY_bZ_b$ and $C_1=X_cY_cZ_c$. The formal event requires $X_iY_iZ_i=X_iY_bZ_c=0$, $B=C_1$, and zero trace of the common product after scaling. These conditions follow by varying the three symbol coordinates in [the two displayed left sides][previous].

* Given $X_i=0$, the two products $B,C_1$ are independent. Both vanish with probability at most $9t^2$. For each prescribed nonzero value, a product hits it with probability at most $t$ by revealing the first two factors. There are at most $q/2$ nonzero trace-zero values after scaling. The contribution, including $X_i=0$, is at most $9t^3+t^2/2$.
* Given $X_i\ne0$, the event $Y_i Z_i=0$ has probability at most $2t$ independently of the remaining coordinates used. We also need $Y_b=0$ and $C_1=0$, or $Z_c=0$ and $B=0$. Either conjunction costs at most $3t^2$ since the singleton and corresponding product are independent. This contributes at most $12t^3$.

It follows that $2 f_L\le(q-1)(q^7+42q^6)$, so $f_L<(q-1)q^7\le f_P$ for $q>42$. The previous section forces the same $q$ if $C/A$ agrees, and here $R=q^9$ is then also the same. The displayed equation for $r$ makes agreement impossible. Consequently the two graphs cannot even have proportional counts at these two degrees.

## Reproduction and limits

Run `sh replay.sh` with Lean 4.34.1 through Elan and Python 3.10 or newer. [Degree.lean](Degree.lean) checks the row-to-threshold arithmetic over natural numbers, including the floor and the unreduced sparsity fraction. [Profile.lean](Profile.lean) checks the arithmetic from the counting identity and event bounds through field and recipe separation, with arbitrary positive repetitions. The Lean arguments start at the displayed counts and inequalities. The graph interpretation, event bounds, degree argument, and reliance on [the previous optimality result][opt] are written mathematics. This is a standalone Std replay. It does not rebuild the PCP or graph reductions.

[check.py](check.py) independently counts printed events by supports of sum-one vectors and formal events by the nine zero/nonzero indicators. It tests all three helpers, both event bounds and the two threshold formulas for 159 field powers. Its artificial common multiples are for checking arithmetic only. The smaller fields test identities outside the theorem's parameter range. Compare [the Python output](expected-python.log) and [16 Lean axiom reports](expected.log) with [the clean replay](verified.log).

[previous]: ../../v1-audit/185/Counts.md
[projection]: ../../v1-audit/184/Projection.md
[opt]: ../../v1-audit/185/Optima.md
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Statements.lean#L14-L48
[pcp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/PCP.lean#L22-L43
[exponent]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity.lean#L67-L79
[copies]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/SparsestCut.lean#L221-L243
[first]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/First.lean#L22-L104
[scatter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/Scattering.lean#L21-L26
[listing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity.lean#L54-L65
[gadget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L5-L13
[network]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Network.lean#L20-L49
[cliques]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Cliques.lean#L29-L41
[constant]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Gadget.lean#L69-L76
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Cost.lean#L21-L39
[bisect]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Bisection.lean#L19-L25
[sparse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/SparsestCut.lean#L78-L92
[printed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L22-L51
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Tests.lean#L35-L71
[offsets]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/lowdegree.tex#L18-L24
[slots]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Constraints.lean#L35-L58
[equations]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Equations.lean#L47-L68
[identity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Identity.lean#L65-L84
[minors]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/minors.tex#L34-L53
[distance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/lowdegree.tex#L5-L16
