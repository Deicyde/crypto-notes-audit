# Note 161 · When equal blocks suffice for Theorem 1.3

**Testing equal blocks suffices for the asymptotic theorem, even if the tests use only one rounded block count per length.** The [earlier example](../../v1-audit/161/README.md) correctly distinguishes two tests with the same number of blocks at a fixed length. The distinction disappears in the main theorem because its constants are existential. We checked the finite step in both directions and found a sharp threshold.

The [abstract](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/intro.tex#L1-L3) describes equal blocks. [Definition 1.1 and Theorem 1.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/intro.tex#L10-L29) allow arbitrary disjoint sets. [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Definitions.lean#L19-L34) quantifies over every such family before choosing a decomposition. The [formal theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Statements.lean#L19-L23) uses that definition, and the [block conversion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Blocks.lean#L69-L84) takes the family and its disjointness directly. The [last step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Main.lean#L47-L73) transfers the result to shallow formulas and circuits. The following independent reduction explains how much those choices matter.

## A sharp finite threshold

Take a function on $n$ bits, an integer $k≥1$ and a fixed budget of at most $2^Λ$ products. Test every family of $k$ disjoint sets of size $r=⌊n/k⌋$. If $k$ divides $n$, these are full equal partitions. Each product has one factor per set, and that factor must ignore all coordinates in its own set. The sum is modulo two.

**Passing all these tests guarantees the same budget for every family of $T≥2k-1$ disjoint blocks.** The new family may leave bits unused or have empty blocks.

1. At most $⌊n/(r+1)⌋≤k-1$ of the new blocks can have more than $r$ bits. Select $k$ of the remaining blocks.
2. Enlarge the selected blocks disjointly to size $r$. There are enough positions because $kr≤n$. Coordinates belonging to unselected blocks are available for this step.
3. Take the decomposition for those enlarged sets. Its factors still ignore the smaller selected blocks. Give the other $T-k$ blocks a constant factor of one in every term. The same number of products computes exactly the same function.

[Rows.lean](Rows.lean) proves the counting and filling steps. [Transfer.lean](Transfer.lean) proves the implication with the original field, dependence condition and product budget. The proof of filling chooses a family with maximal total cardinality and inserts an unused coordinate if a row is short.

**For every $k≥3$, replacing $2k-1$ by $2k-2$ fails in general.** Set $n=2k(k-1)$. Split each of $k-1$ intervals of length $2k$ into a singleton and the remaining $2k-1$ positions. Accept just the $2k-2$ strings marking one whole part with ones and every other position with zeros.

For $k$ disjoint test rows, an extra string is forced into every one-product representation exactly when the rows can each contain a different whole part. To see this, use for each row the strongest permitted test, agreement with some accepted string outside that row. If an unaccepted string passes, its witnesses must be distinct. A repeated witness agrees with it everywhere. At each coordinate at most one witness disagrees with the string, and at most one witness has a one. With at least three rows, the string must be zero. Thus every row contains its witness's entire part. Conversely, such a matching forces the zero string to pass.

Every equal row has size $2k-2$. Only the $k-1$ singleton parts fit, so all equal tests pass with one product. The original $2k-2$ parts fail because each contains itself. For $k=3$, the example has 12 bits and parts of sizes 1, 5, 1, 5. Every split into three rows of four bits passes. A balanced OR of equality tests has logarithmic depth. The obstruction concerns the one-product budget, $Λ=0$.

[Lower.lean](Lower.lean) proves the matching criterion and constructs this partition for every $k≥3$. It uses the [earlier Boolean support model](../../v1-audit/161/Blocks.lean). A row fitting in a list of length $r$ has at most $r$ elements and conversely. Intersection is multiplication of bits. The example is nonempty, so a representation by at most one product must use one.

## From full equal partitions to the main theorem

Suppose the conclusion were known only for equal partitions covering the whole input, only at lengths $N$ divisible by $k=⌈(\log_2 N)^c⌉$, for a fixed natural $c$ supplied for the depth constant. Even this restricted version implies Theorem 1.3 with adjusted constants.

For an arbitrary large $n$, let $s=⌈\log_2 n⌉+1$, $k=s^c$ and $N=k⌊2^s/k⌋$. Then $n≤N≤4n$ eventually. Also $0≤2^s-N<k$, so $s-\log_2 N=O(k/2^s)$. For $c≥1$, the mean value theorem gives $0≤s^c-(\log_2 N)^c=O_c(s^{2c-1}/2^s)<1$. Thus the prescribed ceiling is exactly $k$. For $c=0$ it is always one.

Pad the function to $N$ inputs by ignoring the extras. Its [formula depth](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Definitions.lean#L44-L61) is unchanged, so the equal-partition hypothesis applies at depth constant $\max(d,0)$. Eventually every $T≥(\log_2 n)^{c+1}$ satisfies $T≥2k-1$. Apply the finite implication to the original blocks embedded among the $N$ positions. Set the extra inputs to zero in every factor. A factor ignoring its assigned block still ignores it after substitution. This gives the desired decomposition for the original function, at cost $N^{1-ε}≤n^{1-ε'}$ for any fixed $0<ε'<\min(ε,1)$ and all large $n$.

The converse follows by specializing the original theorem. This argument explains why the finite example leaves the numbered theorem intact. It does not preserve every numerical choice of $c$ and $ε$.

## Reproduction and scope

Use absolute paths for the two repositories.

```sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake env sh "$AUDIT/audit-dec27/balance161/replay.sh" "$SOURCE"
```

The [extractor](extract.py) reads lines 3–61 of the pinned definitions from Git, narrows the Mathlib imports and closes the namespace. The [runner](replay.sh) rebuilds those declarations and the four proof files in a temporary directory, rejects warnings and placeholders, and compares [15 axiom reports](expected.log). Lean proves the finite transfer including depth preservation, padding and restriction, as well as the lower example in the support model. The rounding estimates, the correspondence between Boolean predicates and field-valued products, and the logarithmic-depth implementation of the example are written arguments. This check does not rebuild the upstream theorem.
