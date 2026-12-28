# Note 184 · Six incompatible constraints on four table positions

**The same circuit assignment can satisfy both sets of equations on the Boolean cube. No single table can pass even the six checks below.** This is a local check of [finding 111](../../v1-audit/184/Shared.md) under its alignment. It works even for an arbitrary table with no low-degree, linearity or consistency guarantee. Removing any one of these six checks allows the other five to pass.

## What can be shared

Use an ordinary acyclic NAND circuit with only input wires and gate outputs, in topological order. The output $o$ can be of either kind. Use the same field, cube positions, matrix coordinates and certificate shift for the two constructions, as in the [original comparison](../../v1-audit/184/Shared.md#compare-identical-spaces). The two extra names $b,c$ are the formal zero and one wires. Neither is a gate output or $o$. This avoids the [netlist convention][net] that a gate reading itself or a later gate receives zero.

Given an accepting input, assign each wire its computed value, set $b=0$ and $c=1$, and put zero at all remaining unused corners. The [printed equations][paper] and the [formal equations][formal] then hold. In characteristic two the NAND polynomial in both systems says $xy+z+1=0$. The common zero padding matches the [specific Lean witness][extend]. The [printed prover][prover] can therefore take the same extension by minors $A$. With their **own** certificates, both honest proofs pass all their own tests. In particular the certificates do not enter the corner equations, where [the shift vanishes][shift]. Each of these two honest tables also passes the other verifier’s seven tests outside the vanishing branch and all its vanishing tests on corner triples. The two tables have identical first three coordinates. A table can fail the other verifier off the cube while remaining well-typed throughout.

## Six checks

Take $t$ outside $\{0,1\}$ and $M=tI_s$. All diagonal matrices are [in the space][minors]. At this point the [minor extension][minors] of the indicator of a Boolean corner $u$ is

$$L_u(M)=\prod_{i:u_i=1}t\prod_{i:u_i=0}(1+t)\ne0.$$

Indeed on diagonals the principal minors are the square-free monomials, and this is the usual multilinear indicator evaluated at $M$. For a triple of diagonal blocks the three indicators multiply. Define $\beta=L_b(M)^2$ and $\gamma=L_c(M)$.

Take the two places $P=((M,M,b),0)$ and $Q=((M,c,c),0)$, identifying corner names with diagonal matrices. Write $z,w$ for the first three symbol coordinates at $P,Q$, respectively. Write $d_P,d_Q$ for the changes in the fourth coordinate under the common shift at each place. The two shifted positions and the two original positions are all distinct. The first block gives a shift coordinate $t^2-t\ne0$, and the two triples differ.

At each place require **both** vanishing tests. In the table each row gives two equalities, one per verifier.

| Place | Printed verifier | Lean verifier |
|---|---|---|
| $P$ | $\beta(z_1z_2+z_3)=d_P$ | $\beta z_3=d_P$ |
| $Q$ | $\gamma(w_1w_2+w_3)=d_Q$ | $\gamma(w_3+1)=d_Q$ |

Only the equations whose third index is $b$ or $c$, respectively, can contribute. The extra formal output check at $(o,b,c)$ disappears at $Q$ because the second block is $c$, different from $b$. The printed output check has third index $o$. The gate and input rows vanish on both slices. This uses the [coefficient extension][coefficient] before evaluating the [actual symbol][tests]. It does not assume the symbol comes from a function on the individual blocks.

Use two further [consistency checks][tests] from either verifier, requiring $z_1=w_1$ and $z_2=w_1$. Both can compare to $Q$ because the first two blocks of $P$ are the first block of $Q$. Each choice has positive probability. The four vanishing checks give $z_1z_2=0$ and $w_1w_2=1$. The consistency checks would then give $w_1^2=0$ and $w_1\ne0$.

### Removing one check

Set $z_3=w_3=0$. The assignments below pass precisely the five retained checks. To realize the indicated differences in one table, give both base positions fourth coordinate zero and give the two shifted positions fourth coordinates $d_P,d_Q$. All other entries are arbitrary.

| Omitted | $(z_1,z_2)$ | $(w_1,w_2)$ | $d_P$ | $d_Q$ |
|---|---|---|---|---|
| Printed at $P$ | $(1,1)$ | $(1,1)$ | $0$ | $\gamma$ |
| Lean at $P$ | $(1,1)$ | $(1,1)$ | $\beta$ | $\gamma$ |
| Printed at $Q$ | $(0,0)$ | $(0,0)$ | $0$ | $\gamma$ |
| Lean at $Q$ | $(0,0)$ | $(0,0)$ | $0$ | $0$ |
| First consistency | $(0,1)$ | $(1,1)$ | $0$ | $\gamma$ |
| Second consistency | $(1,0)$ | $(1,1)$ | $0$ | $\gamma$ |

Minimality is for this set under deletion. There could be smaller inconsistent sets elsewhere. This argument alone gives no constant rejection fraction. The [quantitative comparison](../../v1-audit/184/Shared.md#how-many-table-entries-have-to-change) uses decoding and distance as well. Neither the [paper theorem][theorem] nor the [formal theorem][statement] requires a shared table.

## Reproduction and limits

Run `sh replay.sh` with elan and Lean 4.34.1. [Local.lean](Local.lean) checks nonzero weights and shift, the two slices with arbitrary remaining rows avoiding the two third indices, the contradiction and all six deletion witnesses. The [expected](expected.log) and [replayed](verified.log) reports use strict warnings. The field laws needed by the computation are explicit hypotheses. The alignment, the diagonal-minor formula, the identification of circuit rows and the embedding of the four positions into the source verifier are written arguments. This replay uses Std and does not rebuild the PCP development.

[net]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Netlist.lean#L15-L32
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L22-L36
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Equations.lean#L35-L72
[extend]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Identity.lean#L120-L143
[prover]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L53-L63
[shift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Identity.lean#L21-L32
[minors]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/minors.tex#L40-L60
[coefficient]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Identity.lean#L65-L84
[tests]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Tests.lean#L35-L71
[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L9-L18
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Statements.lean#L29-L40
