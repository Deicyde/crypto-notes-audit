# Note 184 · Does the verifier disagreement invalidate Theorem 8.2?

**Finding 111 reproduces.** A proof accepted by one construction can be a poor proof for the other, even for the same satisfiable circuit. [Theorem 8.2][paper] and its [Lean statement][formal] each require their own successful proof. Neither requires reusing the same table. The [formal construction][proof] supplies its own witness. On unsatisfiable circuits the two lower bounds apply separately to every table. The discrepancy leaves both conclusions intact.

## Which probabilities were checked?

Use the [aligned NAND constructions](Shared.md#compare-identical-spaces) with a common field, names, directions and coordinates. The [appendix][appendix] permits the larger space. The [off-diagonal basis][basis] and the [coordinate form][shift] of the [printed shift][Z] give the same second query in the vanishing tests. The [formal tests][tests] and [printed list][lists] give each of eight branches weight $1/8$. All percentages here refer to uniform constraints with multiplicities, before converting to fair bits. The comparison makes no assertion about arbitrary encodings of the same theorem.

Write $q=\ell^2$, $\ell=2^j$, $j\ge23$, and $\delta=(2\ell+13)/q$. We checked the [strengthened argument](../../audit-dec27/robust184/README.md) against the [printed equations][eqP] and [formal coefficients][eqL]. In characteristic two the NAND coefficients agree, the formal constant rows cancel the linear terms at their two names and the output tests use different coordinates. In the row comparison, the unrestricted first reading is eliminated before applying the degree bound along the first axis. A zero first reading is covered separately by the nonzero value at the constant-one column. Both cross products therefore use degree at most two in the axis being counted. The [distance lemma][dist] bounds the zero fraction of each nonzero cross product difference by $4/q$. The second moment uses a common column and **independent rows**, with discarded rows still in the denominator.

For a shared table let $r_P,r_L$ be the two rejection probabilities. Three consistency failures and two vanishing failures cover all but at most $\delta$ of coupled trials. The consistency branches are counted twice in $8(r_P+r_L)$, so this gives a lower bound. At the smallest field,

$$
r_P+r_L\ge (1-\delta)/8
=\frac{70368727400435}{562949953421312}.
$$

The bound increases with $j$ since $\delta=2/\ell+13/\ell^2$ decreases. In particular $\delta<(2^{20}+1)/2^{42}$, the estimate used in the replay. Even after subtracting $2^{-52}$ it exceeds **12.499997%**. For an arbitrary table the guarantee for at least one verifier is **6.2499985%**. The larger number requires a good proof for the other verifier or a statement about the sum.

## A second check of the 99.9984% claim

A high rejection rate alone would leave room for changing a small fraction of positions. Here is a direct way to check the stronger conclusion without extending a soundness theorem past its strict hypothesis.

Let $P,L$ be two tables, each rejected with probability at most $2^{-52}$ by its own verifier. Let $D$ be their fraction of unequal **four-element symbols**, counting whole positions. Apply the coupled trial above to $P$, but run the formal vanishing test on $L$. The union of the three printed consistency failures and the printed vanishing failure costs at most $8\cdot2^{-52}$, since all four are branches of one verifier. The formal vanishing failure costs at most another $8\cdot2^{-52}$. Unless the tables differ at the base position or its translate, the formal vanishing decision on $L$ is identical to its decision on $P$. Each position is uniform because translation in the last component is a permutation for every fixed triple. Independence between the two positions is unnecessary. Thus

$$
1-\delta\le 2^{-48}+2D,\qquad D>0.49999988.
$$

Now use the [two decoders][decode]. Their hypotheses allow equality. Each of the four readings differs from its decoded value on at most $\epsilon=2^{-17}$ of the positions. Equal decoded pairs would imply $D\le8\epsilon$, contradicting the preceding bound. Some decoded function therefore differs. Each function has degree at most nine along at least $7/8$ of the directions, so the difference has that degree along at least $3/4$. By the distance lemma its zero set has mass at most $18/q$. For the fourth coordinate the extra dot product with a uniform vector costs at most $1/q$ more, since a nonzero linear functional has a kernel of relative size $1/q$. Taking just the separating coordinate and its two decoding errors yields

$$
D\ge 1-19/q-2\epsilon>0.999984.
$$

This does not imply that 99.9984% of individual bits change. In the [same-assignment example](Shared.md#how-many-table-entries-have-to-change) the first three field elements agree everywhere.

## Reproduction and limits

From the audit root run **sh audit-dec27/robust184/replay.sh** and **python3 -B v1-audit/184/compare.py**. The 21 dependency reports and both original finite transcripts matched, including 110,592 coefficient comparisons, 669 incidence cases and 5,184 corner and slice checks. The small fields test algebra only.

In this directory run **lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Coupling.lean** and compare the [log](Coupling.log). In the [new check](Coupling.lean), a hit means agreement of the two left sides on the three fresh readings. The trial cover says that both tests passing, with the three consistency checks passing and no symbol change at the two queried positions, forces a hit. Lean proves the union and count inequalities from the stated trial cover, marginal bounds and decoder alternatives after clearing denominators. The source correspondence, applicability of the distance estimates and decoder alternatives were checked by hand. No full PCP build was run.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L9-L18
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Statements.lean#L29-L40
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Construction.lean#L56-L84
[appendix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/curve.tex#L4-L10
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Minors/Space.lean#L38-L56
[shift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Identity.lean#L22-L27
[Z]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/minors.tex#L64-L67
[tests]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Tests.lean#L35-L71
[lists]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L38-L51
[eqP]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L22-L36
[eqL]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Equations.lean#L41-L72
[dist]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/lowdegree.tex#L5-L16
[decode]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Decoding.lean#L69-L105
