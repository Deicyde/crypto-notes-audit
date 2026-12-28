# Note 184. Does the disagreement survive fair coins and repetition?

**Yes, for the aligned pair of constructions.** Suppose one fixed proof is accepted with probability at least $1/2$ after repetition. The other verifier accepts that proof with probability below $2^{-(2^{48})}$. If two proofs each reach $1/2$ in their own verifier, more than **99.9984% of their 184-bit symbol blocks** differ. These counts cover the finite table addressed by the verifiers. They give no comparable percentage for individual bits or for the unused tail of the infinite bit oracle.

This checks the transfer of [finding 111](../../v1-audit/184/Review.md) past the uniform list stage. The [paper’s Theorems 1.1][gap] and [8.2][algebraic] and the [Lean conclusions][statements] survive. Each construction gives its own perfect proof on a yes-instance. On a no-instance each list separately rejects every table with probability at least $2^{-52}$, so the chosen repetition criterion puts every proof strictly below $1/2$ acceptance. The [class definition][class] permits a different verifier for each language and never asks for interchangeable proofs.

## Which verifiers?

Use [the same alignment](../../v1-audit/184/Shared.md#compare-identical-spaces) at $j=23$, including the same topologically ordered NAND circuit without primitive constant wires, field, names, directions, coordinates and shift. Use the same [point numbering and bijection][table] between four field elements and a 184-bit word. The two verifiers need not order their constraint lists identically. Apply the [source's fair-coin conversion][pick] and [independent repetition][repeat] to each list. In particular, use the round criterion for the published gap, without the optional smaller round count in the [separate soundness analysis](../../v1-audit/184/README.md). The paper itself gives a list. We choose this implementation for both lists. The same bit oracle gives the same field table on both sides since numbering and the alphabet map coincide.

A common NAND conversion makes the comparison available for any NP language. Start with the same [Cook–Levin circuit][cook] on each input. Add a dummy input $z$ and use three NAND gates to form $\neg z$, $1=\operatorname{NAND}(z,\neg z)$ and $0=\operatorname{NAND}(1,1)$. Redirect constant sources to these gates. A gate input naming a non-earlier gate reads zero by the [netlist definition][net], so redirect it to the zero gate as well. Each binary truth table uses at most twelve more gates. For $B(x,u,v)$ selecting $u$ when $x$ is true and $v$ otherwise, use

$$
B(x,u,v)=\operatorname{NAND}(\operatorname{NAND}(x,u),\operatorname{NAND}(\operatorname{NAND}(x,x),v)).
$$

Select between the two truth-table entries in each row using the second input, then between rows using the first. Induction in the old gate order preserves every gate value. Redirect the designated output to its translated wire, including when the output is an input or constant. Every old assignment extends with either value of $z$, and restricting any new assignment preserves acceptance. The table expansion and renumbering are polynomial under the [unary and full-table coding][code]. This **added** common preprocessing exhibits a choice of two class verifiers. The [upstream class reduction][reduce] does not require its original circuits to be NAND circuits.

## From a repeated acceptance to a list bound

Let $r$ be the fraction rejected in a uniform list, with multiplicity, and let $p$ be the one-round rejection probability with fair coins. A surjection from at most twice the list size gives $r\le 2p$, even if the default row rejects. This also covers the [alternative surplus allocation](../fair184/README.md) when used directly with the same round criterion. The argument does not require exact sampling of list entries or uniform fair-coin query positions.

The source passes half of the list gap to the repetition lemma. Each verifier uses a constant $T$ satisfying $(1-2^{-53})^T<1/2$. On a fixed proof the actual acceptance is $(1-p)^T$ because the coins for different rounds are independent. Thus acceptance **at least** $1/2$ forces $p<2^{-53}$ and $r<2^{-52}$. This applies even at equality. For two individually successful proofs the [uniform-list distance estimate](../../v1-audit/184/Review.md#a-second-check-of-the-999984-claim) now applies directly. The common bijections and [fixed bit addresses][bits] preserve exactly which symbol blocks differ.

For the **same** proof, let $s$ denote the second list's rejection. The [coupled inequality](../robust184/README.md) gives

$$
8(r+s)>1-(2^{20}+1)/2^{42}.
$$

Hence $s>0.12499997$, so the second one-round fair rejection exceeds $1/17$. Sixteen independent rounds accept with probability below $(16/17)^{16}<1/2$. Bernoulli’s inequality gives $(1-2^{-53})^T\ge 1-T2^{-53}$, so every allowed round count exceeds $2^{52}$. The second verifier has at least $2^{48}$ disjoint groups of sixteen rounds. Passing all remaining rounds can only decrease its acceptance.

## Verification

Run `sh audit-dec27/coupling184/replay.sh` from the audit root. The script compiles [Amplify.lean](Amplify.lean) using Lean 4.34.1 and Std with warnings as errors and checks [ten dependency reports](expected.log). The three Boolean lemmas verify the local NAND gadgets. The other seven prove the power bounds, inversion and transfers with natural-number counts. Use a common positive denominator $N$ divisible by $2^{53}$ for the one-round probabilities, and set $d=N/2^{53}$. The two round counts may differ. The file takes the sampler inequalities and the previous uniform-list bounds as hypotheses. The netlist translation, correspondence to the source and multiplication of independent probabilities are written arguments. No upstream PCP build was run.

[gap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/intro.tex#L16-L24
[algebraic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L9-L18
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Statements.lean#L18-L40
[class]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Definitions.lean#L48-L57
[table]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Class/Gap.lean#L26-L67
[pick]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Class/Repetition.lean#L74-L114
[repeat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Class/Repetition.lean#L43-L72
[cook]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Circuit/CookLevin.lean#L155-L157
[net]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Netlist.lean#L15-L43
[code]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Definitions.lean#L7-L14
[reduce]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Class/Repetition.lean#L116-L123
[bits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Class/Repetition.lean#L99-L114
