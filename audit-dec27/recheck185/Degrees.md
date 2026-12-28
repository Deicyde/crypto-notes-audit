# Equal thresholds with the same constraint checks

On [the one-input circuit][projection], the [published comparison][counts] fixes a particular decomposition of the vanishing check. We keep the two verification rules, all their respective addresses and probabilities, and the Lean verifier and parity construction at the same legal parameter choice. We normalize the two exact lists to a common length. We change how the printed equation is written at a repeated address. This is allowed by [Note 185's input specification][iface]. It is an alternative presentation for testing the scope of the audit. We do not attribute this choice to the authors.

## Moving one polynomial

Use the same field $4^{91}$, coordinate system, direction law and cube embedding on both sides. Let $x=(M,v)$ and $y=(M,v+Z(M))$. Write $P$ for the printed left side, $R$ for the formal left side and $z_4$ for the fourth coordinate of a symbol. Both left sides depend only on the first three coordinates. The [displayed equation][rows] and [formal test][tests] admit these three slots plus eight zero pads.

| Presentation | At $x$ | At $y$ | At $x$ |
|---|---|---|---|
| Original comparison, printed | $P$ | $-z_4$ | $z_4$ |
| Redistributed, printed | $R$ | $-z_4$ | $P-R+z_4$ |
| Formal | $R$ | $-z_4$ | $z_4$ |

The first two rows give equal sums on **every** proof. Every polynomial still has degree at most two. The coefficients can be computed from the circuit alone with the same polynomial-time algorithms used by the two reductions. If desired, apply this change only on the single circuit in question, leaving every other input alone.

The [parity correction][rhs] counts, modulo two, the slots whose traces after multiplication by a common scalar vanish identically. The last two rows have identical corrections for every $M,v$ and scalar. In their third slots, fixing the first three coordinates leaves a translation of the fourth coordinate, so the ranges agree even before taking traces. See [the binary-coordinate proof][holder]. This covers coinciding addresses and the zero scalar.

The other seven tests have the same right-side distribution, since [their active terms][arity] match. Scattering keeps the right side and multiplies the arity by 255. After [exact listing][listing] and repetition to a common length, all counts by arity and right side agree. Hence graph orders, both thresholds and, by [the exact optimum argument][opt], both optimal values agree. For sparsity, include the prescribed factor of $m$ in the row count, where $m$ is the common number of variables. All hypotheses used for that argument survive, including uniform addresses, honest satisfaction, the degree bound, and independent scatter offsets on every occurrence.

In particular the printed constant proof still gives an optimal cut with one repeated word. [The alignment bound](README.md) excludes every near-threshold formal bisection from using those signs under the stated label correspondences. Equal optimum values leave this obstruction intact.

## Why the full degree sequences can agree

Use the **same** attachment convention on both sides for this additional comparison. In [the paper's convention][print], the extra degree at position $i$ of a variable clique counts the incident auxiliaries for rows using that variable at position $i$. Single-position laws conditional on length and right side suffice. For vanishing the addresses agree slot by slot and independent uniform base polynomials hide the shifts. In the other branches the correction is fixed given the test and whether the scalar is zero. All single addresses are uniform. Thus these degree counts agree.

[Lean's convention][prefix] attaches an auxiliary to a prefix of a clique, of size equal to [the multiplicity of that variable in the row][layout]. Here single-position marginals would be insufficient. Fix one variable $(a,p)$ and compare its entire distribution of multiplicities, conditional on arity and right side.

1. Each constraint slot starts with two polynomial labels $b,b+s$ at the same address. The base $b$ is uniform and the correction ensures $s\ne0$. Fix the address and all field parts of the [two fresh cubes][scatter]. For any other nonzero shift $t$ there is a binary linear involution $T$ with $Ts=t$. Choose a linear functional $\lambda$ taking value one on both and use $Tz=z+\lambda(z)(s+t)$. Such a functional exists also when $s=t$.
2. Replace the base by $p+T(b+p)$ and every [quadratic mask][cube] in both cubes by its image under $T$. These are bijections preserving the independent uniform draws. Every resulting polynomial label $w$ becomes $p+T(w+p)$, so the indicators of hitting $p$ agree simultaneously at all 510 positions. [Lean checks the involution and hit equivalence][hit]. Different slots have independent bases and masks. This coupling can depend on the target variable since a degree uses just one target at a time.
3. It remains to compare the address multisets of slots. Vanishing, homogeneity and both degree tests already match. For additivity the [printed padding][rows] repeats $v$ while [Lean pads][slots] at $v+w$. Replacing $(v,w)$ by $(w,v+w)$ permutes the independent samples and makes the third address $v$. Slot order does not affect total multiplicity.
4. Consistency links $x_b=y_1$, with $x,y$ uniform subject to that condition, using one-based indices. Print repeats $x$ and Lean repeats $y$. Let $S$ interchange matrix coordinates $b,1$, leaving the certificate vector alone. Put $D(z)=a+S(z-a)$. The pair $(D(y),D(x))$ is uniform on the same relation since $a_b+y_1-a_1=a_1+x_b-a_b$ in characteristic two. The map is an involution. It fixes the target $a$ and interchanges the repeated role. Apply $S$ to all field directions in the scatter. Their [three matrix blocks are independent with identical laws][directions], and $D(z+\alpha h)=D(z)+\alpha Sh$. Every address-hit indicator is preserved after permuting the slots.

Thus both endpoint rules separately give the same degrees at corresponding variable vertices across the two systems. Anchor and auxiliary degrees follow directly from the row counts. The other three parity tests, and any added edges for sparsity, use the same rule on each side.

This does not identify the graphs. In particular if each system uses **its own** endpoint rule, the [earlier endpoint comparison](../../graph-cuts/Attachments.md) still gives different degree sequences for bisection. Apply it first to the redistributed list, then use equality under the common prefix rule just proved. The degree-matching argument never supplies one coupling of all variables simultaneously.

[projection]: https://github.com/Deicyde/crypto-notes-audit/blob/b4d40cc7ba0086986739f3fce354dda316a5ff44/v1-audit/184/Projection.md#L1-L48
[counts]: https://github.com/Deicyde/crypto-notes-audit/blob/b4d40cc7ba0086986739f3fce354dda316a5ff44/v1-audit/185/Counts.md#L3-L107
[iface]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/pcp.tex#L22-L35
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L22-L51
[tests]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Tests.lean#L35-L71
[rhs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/First.lean#L49-L79
[holder]: Slots.lean#L25-L49
[arity]: https://github.com/Deicyde/crypto-notes-audit/blob/2352d090b7a1bdfd5ec6d3855a71bcb8352fbaf1/audit-dec27/counts185/README.md#L11-L43
[listing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity.lean#L54-L65
[opt]: https://github.com/Deicyde/crypto-notes-audit/blob/643b8f7e873f3662c68290d4bba78b1f0ed9f681/v1-audit/185/Optima.md#L1-L88
[print]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L27-L45
[prefix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Cliques.lean#L29-L41
[layout]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Network.lean#L20-L49
[scatter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/Scattering.lean#L19-L32
[cube]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/Cubes.lean#L60-L77
[hit]: Slots.lean#L52-L151
[slots]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Constraints.lean#L33-L48
[directions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Completeness.lean#L38-L43
