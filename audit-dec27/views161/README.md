# Note 161 · Can the views be chosen after the function?

**Theorem 6.3 commits to one family of views before the function is chosen.** Both the paper and Lean make that promise. We tested it by deriving a restriction on *every* such family. For an even number $K≥2$ of players, at least one layer and $A≥3$, the players together must receive at least $2(n-K^2)$ bits of views, counting repeated information. For example, at $n=K^3$ this is a fraction $2-2/K$ of the input length. The paper’s upper bound is compatible with this requirement.

## Reading the theorem

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/statements.tex#L13-L27) and [formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Statements.lean#L73-L86) choose the number $σ$ of parities per player and the maps $V_a$ after $K,n$, before the length $p$ of the public input and before the layered function $f$. The factors can depend on $f$. For each input at most one transcript contributes a nonzero product. The [construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/NormalForm.lean#L80-L94) chooses the views at that exact point, then takes the factors from the protocol. The check named `unpack` recovers the quantifiers by definition.

With $p=0$, a single input coordinate qualifies at any depth. The [layer definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Definitions.lean#L90-L116) permits empty layers and includes the input bits. Two inputs giving every player the same view would therefore agree on every coordinate. This gives $n≤Kσ$ and rules out exponent $e=1$ for $A≥2$. Indeed at $n=K+1$, for each $K≥2$, the upper bound $Kσ≤n$ would force equality with a nonmultiple of $K$.

## A test that also uses disjointness

Split the players into two teams in any way. A team misses a direction if adding that vector to the input never changes any of its views. The missing directions form the kernel of its combined linear map. **One team must miss at most $K^2$ independent directions.** This holds for $K≥2$, $A≥3$ and at least one layer.

1. Suppose both teams miss at least $m=K^2+1$ dimensions. Encode one $m$-bit string linearly and injectively into each kernel and add the two encodings. Their images meet only at zero by joint injectivity. Thus a linear decoder can recover both strings on this grid.
2. Choose the function *after* this grid has been fixed. Apply the decoder and compute the [binary inner product](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Definitions.lean#L121-L128) of the two outputs. This uses $m≤K^A$ products of two parities in a single layer and a free sum. Any other layers can be empty.
3. On the grid, each team sees only the string hidden from the other team. Multiplying each team’s factors together gives at most $2^{K^2}$ disjoint products of separate functions of the two strings. The [upstream two-block theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Remarks/TwoBlocks.lean#L80-L109) requires at least $2^m-1$ such products. This is a contradiction. If cancellation were allowed, the inner product itself would need only $m$ products.

Take two teams of sizes differing by at most one. The rank of either combined map is at most $⌈K/2⌉σ$. Adding the kernel dimension for the team above gives

$$n ≤ ⌈K/2⌉σ + K^2.$$

The [passage to short sums](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Main.lean#L40-L61) takes $p=0$ and uses only the sum identity. The [small-view protocol](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Main.lean#L107-L123) uses the underlying protocol construction directly. This check leaves both guarantees intact. The [equal-block question](../balance161/README.md) concerns a different part of the result.

## Reproduction and scope

Use absolute paths, the [pinned source](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) and Lean 4.34.1.

```sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build SumsOfProducts.Remarks.TwoBlocks
lake env sh "$AUDIT/audit-dec27/views161/replay.sh" "$SOURCE"
```

[Budget.lean](Budget.lean) imports the original definitions, statements and proof of the two-block bound. The [runner](replay.sh) compares [19 axiom reports](expected.log). The per-family bound takes the view guarantee as its hypothesis. The last theorem assumes `NormalForm` and derives the strengthened numerical statement. The proof of `normal_form` and its downstream uses were reviewed in source. This replay does not rebuild them.
