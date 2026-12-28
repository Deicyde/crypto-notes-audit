# Note 176 · The smallest tests for the circuit reduction

[The restricted test](../max176/README.md) keeps one position per crossing equation and turns all other bits off. Its numbers of positive inputs, negative inputs and relevant bit positions are **simultaneously minimal** for the [row and column reduction][leaf] used in Theorem 7.2. The same minima can be attained with positives minimal and negatives maximal in the **original** input cube of the [explicit family][explicit]. This answers a different question from how often [finding 65](../../model-examples/Loops.md) changes the function.

Write $v$ for the number of vertices, $r$ for the number of non-loop edges, $\ell$ for the number of loops, $n=r+\ell$, and $R=2^t$ for the number of addresses. Let $d_u$ count the non-loop edges at vertex $u$. Parallel edges count separately. We assume the non-loop graph is connected with at least two vertices, as follows from the [expansion hypotheses][setting]. For the original numbered function, every port equation must occur. This is [guaranteed at all sufficiently large input lengths][number]. The combinatorial results need no further largeness assumption.

| Quantity in the test | Exact minimum |
|---|---:|
| Distinct positive inputs | $R^r 2^{v-1}$ |
| Distinct negative inputs | $2^{r(R-1)+v-1}$ |
| Relevant bit positions assigned to $u$ | $2R^{d_u}$ |

**Scope of optimality.** Keep all the [original rows and columns][rows]. Let $P(x)$ and $N(y)$ be arbitrary Boolean vectors indexed by positions $i$. For each position fix a vertex $u(i)$ independent of $x,y$. We need exactly two conditions.

1. For every $x,y$ some $i$ has $P(x)_i=1$ and $N(y)_i=0$.
2. Each such $i$ witnesses a violation at $u(i)$ on that pair.

These are necessary for true positive and negative inputs with [the original leaf condition][leaves]. Condition 1 follows already from strict separation by any monotone function, even after discarding positions it never reads. Hence the third bound also applies to the distinct input positions read by a monotone separating circuit in this reduction. Positions that never witness a pair may be discarded. There is no requirement in these two conditions that a bit literally encode an equation. The minima do not apply to other reductions or to a smaller choice of underlying rows and columns.

## Why the two input counts cannot shrink

Over the two-element field, a row chooses one address on each crossing edge and a vector $b$ of right-hand sides of odd parity. Call this its row signature. To get $b$, add the incidence sums of the edge flips to the fixed odd charges. These sums attain every even vector. Root a spanning tree and set parent-edge bits from leaves to root to match the required entries. Even parity ensures the root matches. This also describes the possible incidence sums of the addressed table bits.

A column signature lists the sum of the table entries for each vertex and every local tuple of crossing addresses. Two tables give the same signature just when their difference is constant on each crossing edge and those constants have zero incidence sums. Varying one address proves the first condition, after which the second is immediate. The incidence rank is $v-1$, so $2^{r-v+1}$ crossing tables give each signature. Dividing $2^{rR}$ by this number gives the negative count above. Loop data does not occur in either signature.

A violation at $u$ means that the column sum for the row's local addresses differs from $b_u$. This is the [upstream identity][rows]. The following witnesses force the counts.

* **Two different row signatures.** If the addresses agree, pick $u$ where the right-hand sides differ. Choose a column violating the first row only at $u$ by the spanning-tree argument. The second row is satisfied at $u$. If the addresses differ on edge $e$, pick an endpoint $u$. Again arrange a unique violation there for the first row. Adjust the cell on $e$ read only by the second row to satisfy that row at $u$. In either case the two violation sets are disjoint.
* **Two different column signatures.** Extend a local tuple where they disagree at $u$ to global addresses. Take the first column's incident sums and change just the bit at $u$ to form $b$. This vector is odd and attainable. The first column violates only $u$ and the second satisfies it.

If two positive vectors were comparable by inclusion, a witness bit in the smaller one against the constructed column would force a common violation. If two negative vectors were comparable, a witness against the larger one gives the same contradiction. [Optimal.lean](Optimal.lean#L18-L57) checks the inference from disjoint violation sets to incomparable vectors. This proves the first two lower bounds.

## Why even a different encoding needs all those bit positions

Fix $u$ and put $M=R^{d_u}$. Pick **all edge addresses and all column table entries independently and uniformly**. Choose $b$ as above to force a unique violation at $u$. Choose any row realizing this signature. The row is allowed to depend on the column. Every sample must be witnessed by some bit assigned to $u$.

For one such bit $i$, consider every row with $P(x)_i=1$ and the set of its local address tuples at $u$. Write $K$ for the size of that set. Ignore bits never set on a row or never missing from a column. Each tuple then has a unique prescribed $b_u$ across these rows. Indeed, every column missing this bit must violate **every one** of these prescriptions, which would be impossible with both right-hand sides for one tuple.

Each tuple gives a binary linear form on the incident tables, with one coefficient 1 per incident edge. If the $K$ distinct forms have rank $\rho$, at most a fraction $2^{-\rho}$ of tables give all $K$ required opposite answers. Also $K\le2^{\rho-1}$. Evaluation at the table that is one on a single incident edge and zero elsewhere takes the value one on every form. Exactly half their linear span has this value, since $d_u>0$.

Witnessing by $i$ requires both a local address tuple from this set and those opposite table answers. These two **necessary events** are independent, even though the actual row and column need not be. Thus

$$
\Pr[i\text{ witnesses the sample}]\le\frac{K}{M}\,2^{-\rho}\le\frac{1}{2M}.
$$

Covering every sample takes at least $2M$ bits. [Cover.lean](Cover.lean) checks the product estimate and finite union argument given the individual bounds. This proof uses the leaf implication on the entire Cartesian product, including pairs other than the sampled ones.

## Attaining the minima on the original input cube

Each [numbered port equation][ports] has a vertex, an address at each port, and a right-hand side. Every loop contributes two ports, with independently chosen addresses. A repeated listing of the same equation still gives separate input bits. Here the answer is positive when the selected equations have no common solution.

**Positive inputs with one selected bit per vertex.** Such an input is positive exactly when the two ends of every edge, including loops, use the same address and the right-hand sides have odd sum. Matching addresses give the incidence system above, with loops canceled. If the addresses disagree, some vertex has a private table cell that occurs in its equation alone. Root the spanning tree there. Solve all other equations from leaves to root, adjusting each child's selected cell on its parent edge. Only the parent could also read that cell. Finally adjust the private cell. The same construction with any one equation omitted solves the remaining system, proving minimality of each positive in this class. There are other kinds of minimal positive inputs, for example two contrary equations at one vertex.

For each row signature choose one matching position at each vertex. Use equal loop addresses there. With one copy of every port equation there are $R^\ell$ ways to do this per signature. With repeated numbering, for each loop-address choice multiply the multiplicities of the selected equations over vertices and sum these products over loop-address choices. The representatives may be chosen separately for every global row signature. Distinct signatures still give different inputs since the selected positions specify the crossing addresses and right-hand sides.

**All maximal negative inputs.** Each table gives a mask consisting of **every** numbered position it satisfies. Any negative is contained in one such mask. Each omitted bit has an opposite right-hand side already present, so adding it makes the input positive. This proves the exact characterization even with repeats. [Boundary.lean](Boundary.lean#L21-L44) checks both directions.

Every column signature has precisely

$$
2^{\ell(R-1)}
$$

distinct maximal negative completions. To see this, fix a reference address $o$. In addition to the crossing sums, record $y_e(a)+y_e(o)$ for every loop $e$ and $a\ne o$. A full mask determines the crossing sums by putting equal addresses on the two ports of each loop. Changing just one port of one loop then recovers each recorded difference. Conversely these differences give the sum on every pair of loop addresses. All choices are possible independently, by setting each reference bit to zero. [Fibers.lean](Fibers.lean#L65-L135) checks the equivalence and the independent extension. Its lists put paired loop ports first, which preserves the parity and merely permutes the indexing of the address choices.

The full maximal negative count is consequently $2^{n(R-1)+v-1}$. This total also follows from [the earlier rank computation](../../findings-62-65/Ports.md#under-uniformly-random-input-bits-the-difference-is-rare). The completion count describes how those masks split over **each** crossing signature.

**The hard test.** Choose one positive representative per row signature and one maximal negative completion per column signature. The choices are arbitrary. Each selected positive bit is present on the negative exactly when the corresponding crossing equation holds, independent of the chosen loop completion. The owner is the numbered vertex, so the [leaf implication](Boundary.lean#L46-L64) holds for all original rows and columns. Some such bit always witnesses a violation by odd parity. This attains the two input minima and preserves [the circuit lower bound](../max176/README.md#why-summing-the-program-sizes-is-unnecessary), including its gate and largest-program cost. For the position minimum, use one **fixed** positive representative per local crossing equation. Exactly $2R^{d_u}$ positions at $u$ can then witness a pair. Ignoring other positions keeps every pair separated. If a monotone separator is desired on just these positions, take the disjunction, over positive inputs, of the conjunction of their selected bits. Every negative fails each conjunction.

This differs from forcing all unused coordinates to zero. Here a maximal negative includes every satisfied duplicate and many equations with different loop addresses. The improvement concerns the exact scope of the tests, with no larger circuit exponent or new error in [Theorems 1.2 or 7.2][claims].

## Reproduction

Run `sh audit-dec27/full176/replay.sh` from the audit checkout with Lean 4.34.1 through elan and Python 3.10 or newer. The [runner](replay.sh) checks [20 axiom reports](expected.log) from standalone Std proofs. The graph constructions, disjointness witnesses, binary ranks and application of the upstream node theorem are written arguments. The checks do not recompile the upstream project.

[The finite test](check.py) enumerates tables and selections of one numbered bit per vertex on four connected multigraphs. It checks every pair of different signatures for a disjointness witness, every positive representative against every maximal negative, and local coverage for all signed tuple subsets in four small settings. It also computes both ranks on the original [eight-port geometry][geometry] with one-bit addresses for sides 2, 3, 4 and 7. The small examples and illustrative repeated numberings do not satisfy the large-graph and address-size requirements of the asymptotic theorem. [Recorded output](check.log).

[leaf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/tex/circuits.tex#L18-L27
[explicit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L109-L137
[number]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L88-L105
[ports]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L21-L42
[geometry]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Expander.lean#L25-L52
[setting]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/Formula.lean#L47-L56
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/LowerBound.lean#L21-L49
[leaves]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/ToNodes.lean#L114-L124
[claims]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Statements.lean#L63-L74
