# Note 213 · How many disjoint covers survive changes of units?

**The recent [cyclic obstruction][old] holds. It does not invalidate Theorems 1.1, 5.1 or 5.2.** A nonzero signed product of maximum possible length can fail to exist even when a shorter signed product proves coverage. In cyclic prime-power groups one can characterize exactly how many disjoint covering families work simultaneously for every independent choice of unit multipliers.

## The promised conclusion

[Theorem 5.2 on paper][paper] and [CriterionBySubgroups][formal] concern a finite abelian $p$-group. The hypothesis counts occurrences outside every proper subgroup $H$, requiring at least $2d(G/H)-1$. The [conclusion][defs] is that **each target is the sum of some submultiset**. It does not require one subset for all targets, uniformity under changes of entries, or any prescribed product length.

The [proof][finish] uses the case where the subgroup side already covers the group before asking for a maximum-length product in a nontrivial quotient. In [the application to generating sets][main], the pool has at least $2d(G/H)$ outsiders before one deletion. In $C_q$ it has at least $2(q-1)$ units before that deletion, so even the survivors admit a nonzero product of $q-1$ unit factors. [Theorem 1.1][bases] takes the undeleted case. The obstruction in the wider domain of Theorem 5.2 does not transfer to that application.

## An exact test with different quantifiers

Fix $q=p^a$ with $p$ prime and $a\ge1$, and let $G=C_q$. Ignore zeros, which contribute nothing to subset sums and kill signed products. Assign weight $p^i$ to $p^i u$ for $p\nmid u$, and put

$$
W_j=\sum_{i<j} c_i p^i,\qquad c_i=\text{number of positions of weight }p^i.
$$

For any nonnegative integer $m$ the following are equivalent.

1. For **every** independent replacement of the units $u$, one can find $m$ disjoint families of positions, each covering $G$ by subset sums. The families may depend on the replacements.
2. $W_j\ge m(p^j-1)$ for all $1\le j\le a$.
3. There are **fixed** disjoint families of positions, $m$ in number, each giving a nonzero constant vector of signed coefficients for every replacement. The scalar and the subset representing a given target may vary.

The largest such $m$ is therefore $\min_{1\le j\le a}\lfloor W_j/(p^j-1)\rfloor$. These extra quantifiers matter. In $C_8$ the list $(1,1,3,3)$ covers the group but contains no subfamily with a nonzero constant signed vector. Changing the last two entries to $1$ loses coverage. [Examples.lean](Examples.lean) checks both claims using all sublists.

**Necessity.** Set every $u=1$. Modulo $M=p^j$, weights at least $M$ vanish. Each covering family must attain $M-1$, requiring at least that much weight below $M$. Add across disjoint families. The theorem *several_need* in [Examples.lean](Examples.lean) proves this bound for an arbitrary list of covering sublists with disjoint occurrence accounting.

**Extracting the positions.** For $m\ge1$, define one family's prefix weights backwards by

$$
K_a=q-1,\qquad
K_j=\max\{p^j-1,\ K_{j+1}-(W_{j+1}-W_j)\}.
$$

Here subtraction inside the maximum can be truncated at zero. Backwards induction gives $K_j\ge p^j-1$, $p^j\mid K_j+1$ and $K_j+(m-1)(p^j-1)\le W_j$. For the second branch of the maximum the last inequality follows by subtracting the stock increment from the next bound and decreasing the reserve for the remaining families. The divisibility follows because that increment is a multiple of $p^j$. In particular $K_0=0$. Each increment $K_{j+1}-K_j$ lies between zero and $c_jp^j$ and is divisible by $p^j$. Take that quotient of positions of weight $p^j$. The residual stock qualifies for $m-1$ families. [Profile.lean](Profile.lean) proves the full packing equivalence for integer prefix profiles.

**From weights to signed coefficients.** Put $x=X^1-1$ in $\mathbb F_p[G]\cong\mathbb F_p[x]/(x^q)$. The isomorphism follows from $x^q=0$, generation and dimension. A [factor][factor] $X^{p^iu}-1=(1+x^{p^i})^u-1$ starts with $u x^{p^i}$. Thus any selection of total weight $q-1$ gives a nonzero scalar times $x^{q-1}=\sum_{g\in G}X^g$, by the geometric series identity in characteristic $p$. Conversely a nonzero constant vector must have exactly that weight by its lowest term. The [signed subset expansion][coeff] implies ordinary coverage for each chosen family. This completes the written link to (3) and (1).

## What one extra occurrence buys

Write $C_j=\sum_{i<j}c_i$ for the count outside $p^jG$. At the published threshold, $W_j\ge C_j\ge2(p^j-1)-1$. Add a temporary unit and the test gives two disjoint signed certificates. In fact **the original pool admits two certificates sharing only one prescribed unit position**. Each selected family needs at least $p-1$ units, since its total weight is $-1$ modulo $p$. Allocate the prescribed unit to both, then assign every other required position separately. When $q=2$ the two selections may both be that singleton. The combined demand for units is at most $c_0+1$, and the other counts fit without overlap. [Criterion.lean](Criterion.lean) verifies these inequalities.

Two fully disjoint certificates follow if each $C_j$ is increased to at least $2(p^j-1)$. The old bound can genuinely fall short. At $q=8$ the list with one $1$, four $2$s and eight $4$s has outsider counts $(1,5,13)$, meeting every old bound with equality. Every cover needs the sole odd position. Two copies of $(1,2,4)$ can share it and otherwise be disjoint. One such triple already gives a constant nonzero signed vector under all eight possible changes of representatives, despite having only three factors instead of seven.

## Recheck and replay

The earlier calculation of the least possible maximum length uses the lightest factors of the most expensive allowed sorted profile. At $2^{20}$ its first 2,045 entries cost 699,049 and 341 more fit. In the modified profile the unit count alone exceeds the two-part weight limit modulo $p$. For larger quotients at least two weight-$p$ entries survive, so the outsider weight exceeds the limit there as well. In the [resting-level check][rest], bundling to the next index $M_{j+1}$ leaves residue below $M_{j+1}$. The retained multiple lies in $[M_j-M_{j+1},M_j)$, forcing its exact value. The prior [finite output][oldlog] reproduced unchanged.

Run **sh replay.sh** with elan and Lean 4.34.1. The three files have 23 axiom reports in [expected.log](expected.log), independently reproduced in [verified.log](verified.log). They use Std. The Mathlib-dependent upstream modules were not rebuilt. The list model tracks repeated occurrences through sublists, checks it against enumeration and implements the [coefficient shift][factor] directly on finite residues. The translation between profiles and labelled positions, the general group-ring argument and comparison with the original theorem are written reasoning. No generalization of the packing formula to noncyclic groups is asserted.

[old]: https://github.com/Deicyde/crypto-notes-audit/blob/1b515ad1f58ed6851bc8497790934cbd49f257fd/v1-audit/213/Weights.md
[oldlog]: https://github.com/Deicyde/crypto-notes-audit/blob/1b515ad1f58ed6851bc8497790934cbd49f257fd/v1-audit/213/weights.log
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/groups.tex#L5-L18
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Statements.lean#L65-L84
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Definitions.lean#L14-L36
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture.lean#L95-L112
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture.lean#L131-L157
[bases]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Statements.lean#L18-L20
[factor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture/GroupRing.lean#L14-L35
[coeff]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture/GroupRing.lean#L49-L62
[rest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Levels.lean#L74-L86
