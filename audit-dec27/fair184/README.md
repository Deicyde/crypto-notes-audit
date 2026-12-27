# Note 184 · Fair coins can keep the uniform queries and the full gap

**A change to the choice of surplus rows suffices.** With the same number of random bits as the displayed one-round construction, a verifier can keep every original list entry, query a uniform symbol in each of the eleven slots, and reject **strictly more often on every fixed proof it ever rejected**. It still accepts every perfect proof. This is a separate construction for the particular list in the proof.

[Finding 95](../../v1-audit/184/README.md) survives this test. The rejection probability of one constant proof has an odd denominator factor. A bounded number of fair coins cannot reproduce that probability exactly. The new sampler changes the probabilities in a controlled direction.

## Which theorem needs which property?

[Theorem 8.2][paper] asks that each slot of a uniformly chosen list entry be a uniform point. It promises a rejection probability of at least $2^{-52}$ on every proof of a no-instance. The [Lean statement][statements] has the same quantifiers. Theorem 1.1 needs the constraint gap. The [final PCP definition][class] needs perfect completeness and soundness after repetition. Neither of the latter two requires exact simulation of the original list law. **We found no gap in these theorem statements.**

Fix a circuit, field and symbol numbering. Write X for the number of symbol addresses and N for the length of the list, counting duplicates. The [displayed fair-coin conversion][pick] uses the least power of two P **strictly larger** than N. It reserves one outcome for every row and uses a fixed default for the rest in the [specified implementation of the retraction][lookup]. Our change assigns the P − N surplus outcomes to existing rows in different proportions. We compare probabilities on the same proof table, including when a row reads the same address repeatedly.

## Where the extra rejection comes from

One of the [eight tests][tests] is homogeneity. With scalar 1 it compares a symbol coordinate with itself. The [constraint constructor][proportional] puts all eleven queries at the same point in this case. The row always accepts a fixed table. Its probability is positive, so we can reduce the weight assigned to this test and increase the weight of all the other components.

Write $q=4^j$ with fixed $j\ge23$ and $h=8(q-1)$. Divide the original law into h equally likely lists by separating homogeneity according to the nonzero scalar and copying each other branch q − 1 times. Set aside the scalar-one list. It contains one row per address.

Each remaining list i has $b_i X$ entries for a positive integer $b_i$. Every address occurs exactly $b_i$ times at each slot. This follows from [uniformity within each branch][uniform]. Even after fixing a nonzero scalar, multiplication by that scalar permutes the vectors. Let B be the largest of the eight original branch lengths divided by X, so $b_i\le B$.

## A rule for all the surplus outcomes

Let $a=(P-N)/X$. The [budget calculation below](#why-the-original-number-of-coins-suffices) gives $a\ge h^2B$. For each of the h − 1 remaining lists take

$$c_i=\left\lfloor\frac{a}{h b_i}\right\rfloor+1$$

whole copies. At each slot the resulting count **per address** from list i is $u_i=c_i b_i$, with

$$a/h < u_i \le \lfloor a/h\rfloor+B.$$

Fill the remaining space with $z=a-\sum_i u_i$ copies of the scalar-one list. There is room because $\lfloor a/h\rfloor\ge hB$ implies $z\ge B$. The surplus therefore contains exactly $a$ copies of each address at each slot. Keeping all N original rows gives exactly P/X copies per address overall.

For a fixed proof let $p_i$ be rejection within component i. The set-aside component contributes zero. If p is the original verifier’s rejection probability and p′ is the new one, then

$$p=\frac1h\sum_i p_i,\qquad
p'-p=\frac XP\sum_i (u_i-a/h)p_i\ \ge\ \frac XP\,p.$$

The inequality uses the integer bound $hu_i-a\ge1$. Thus the improvement holds simultaneously for every proof with positive rejection probability. It can be extremely small. Perfect proofs still pass, since the construction only repeats existing rows.

## Why the original number of coins suffices

Here we use the [explicit branch lists][branches] and the [product implementation of a mixture][mixture]. A shorter representation of the same law need not have this much surplus.

Let b be the number of coordinates in a matrix block. The [chosen space][space] has b = s + m with s ≥ 1, three matrix blocks and 3b further field coordinates, so $X=q^{6b}$. Let L be the number of vectors in the [curve code][code]. Write A for the number of ordered choices of ten distinct nonzero offsets. The following counts come before any padding with fair-coin words.

| Branch | List length divided by X | Number of branches |
|---|---:|---:|
| Consistency | X | 3 |
| Additivity | $q^{3b}$ | 1 |
| Homogeneity | q − 1 | 1 |
| Degree | $(Lq)^3 A$ | 2 |
| Vanishing | 1 | 1 |

The mixture samples all eight lists before selecting a branch. Consequently N is eight times the product of all eight lengths. Both N and P are multiples of $8X^8$, since X is a power of two and P is a larger power of two. Their positive difference is at least $8X^8$, so $a\ge8X^7$.

The code bound gives $L\le(2^j)^5 s\le q^{3+b}\le X$. Also $A\le q^{10}$ and $q^{13}\le X^3$. Hence the degree entry is at most $X^6$, and so is B. Finally $8q^2\le X$, giving $h^2B\le64q^2 X^6\le8X^7$. This uses only the upper bound on L. No formula for the exact curve orbit size enters.

## Implementation and evidence

For fixed j the lists and the fair-coin outcomes are polynomial in input length. Keep the original injection of row indices into coin words. Enumerate the remaining words in order and assign the indicated extra draws. Every extra draw is one branch choice in the original product list. Complete it with arbitrary fixed choices in the seven unused branches and find its index by enumeration. This gives a surjection onto the original indices and keeps their existing right inverse. The original row order only matters for naming indices.

Apply the [repetition lemma][repeat] directly with this selector. Passing the new power-of-two list through the generic conversion a second time would allocate another bit and create fresh default rows. The [table conversion][table] uses eleven symbols of 184 bits at j = 23. Uniformity concerns the symbol at each slot. A given bit probe reads a specified offset in that symbol. Nothing here promises a uniform location among all 184X individual bits or independence of the eleven addresses.

* [Allocation.lean](Allocation.lean) verifies the simultaneous rounding and filler bounds.
* [Rows.lean](Rows.lean) checks the count for explicit lists, including multiplicities. Its event weights can count slot occurrences or rejecting rows.
* [Retain.lean](Retain.lean) proves the surplus bound, unchanged row support and the quantitative rejection inequality for the list implementation. In the proof $D=N/(hX)$ clears all $b_i$ denominators, since D is the product of the seven non-homogeneity branch lengths. Reordering the original product list by selected branch gives exactly $D/b_i$ copies of component i and D copies of the idle list.

The Lean files use Std. Identifying these lists with the pinned sampler, the field and curve size estimates, and the polynomial implementation are written arguments. We did not extract or rebuild the upstream verifier.

## Reproduction

Run `sh replay.sh` here with Lean 4.34.1 via elan and Python 3.10 or newer. The [runner](replay.sh) checks [19 axiom reports](expected.log) and compares [the finite tests](sample.py) with [their recorded output](sample.log). A four-address example keeps all 144 indices, assigns 256 outcomes and tests all 4,096 patterns of rejection on the active rows. Eighteen large-integer tests use synthetic sizes within the displayed bounds.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L9-L18
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Statements.lean#L16-L40
[class]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Definitions.lean#L48-L57
[pick]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Class/Repetition.lean#L88-L114
[lookup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PolyTime/Search/Numbering.lean#L79-L86
[tests]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Tests.lean#L35-L71
[proportional]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Constraints.lean#L35-L50
[uniform]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Uniform.lean#L48-L73
[branches]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/PolyTime.lean#L29-L78
[mixture]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Directions/Explicit.lean#L36-L71
[space]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Construction.lean#L38-L81
[code]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Curve/Code.lean#L43-L75
[repeat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Class/Repetition.lean#L43-L72
[table]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Class/Gap.lean#L26-L69
