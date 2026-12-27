# Note 183 · Can the same multiplication rule cover every clique size?

**Yes, under the hypothesis of Theorem 1.1.** One fixed rational matrix multiplication identity suffices for the budgets in Theorem 1.1 and Remark 5.1. The graph program can still depend on the clique size. This rules out one way the quantifier concern in [finding 88](../../resource-counts/Uniform.md) might have affected the main result.

## What the source needs

The [baseline test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Statements.lean#L57-L58) permits a new machine for every exponent above Kω. [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Statements.lean#L11-L19) instead takes ω > 2, chooses one positive saving s, then for every K ≥ 2 requires a machine counting 3K-cliques in time O(n^(Kω − s)). [InTime](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Definitions.lean#L36-L45) puts that machine before n and the graph. [The paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/counting.tex#L9-L20) and the [Lean proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Time.lean#L53-L68) choose τ = ω + s/(2K) after K. That order is valid. Neither proof needs the baseline test.

There is a real obstacle to simply fixing τ in that argument. For any fixed x = τ − ω > 0, the excess Kx eventually consumes the entire arithmetic saving 2s. The way around this is to use the paper’s [grouping argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/counting.tex#L23-L25) for the large sizes.

## One choice before K

Choose a rational δ between (ω − 2)/3 and (ω − 2)/2. Put s = η(δ)(ω − 2)/2 as in the [source](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Time.lean#L34-L51). Then 0 < s ≤ 1/4 since ω ≤ 3. Fix an integer L ≥ 4 with Ls ≥ 1, and set

> x = s/(16L), τ = ω + x.

Choose the [rational bilinear identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Background/Bilinear.lean#L56-L80) for τ once. Its block size b, rank bound R < b^τ, coefficients and positive integer scale after clearing denominators are all fixed. For each cost exponent α, apply [the multiplication lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Model/FastMultiplication.lean#L112-L121) to that same identity with [the constants supplied at α](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Time.lean#L16-L32). It supplies the multiplication premise at τ for that model. This is a sufficiency statement. The implementation can also [choose schoolbook multiplication](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Model/Products.lean#L97-L100) when τ > 3.

Apply [saves](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Algorithm.lean#L35-L47) with γ = ω − 2 and arithmetic saving η(δ)γ = 2s. It allows the budget α = j(Kτ − 2s) + r for a clique of size 3Kj + r.

* **2 ≤ K ≤ 8L.** Take j = 1 and r = 0. Then Kx ≤ s/2, so α ≤ Kω − 3s/2 < Kω − s.
* **Any k ≥ 24L.** Write k = 6j + r with 0 ≤ r ≤ 5. Use the same rule with K = 2. Then j ≥ 4L and α = j(2τ − 2s) + r. The margin kω/3 − α is 2j(s − x) − r(1 − ω/3). Since 64x ≤ s, js ≥ 4 and ω ≥ 2, this exceeds ks/7. In particular it exceeds s, which covers k = 3K with K > 8L. For smaller multiples of six the same grouped budget already lies below j(2ω − s) since 2x < s.

All the arithmetic budgets above are at least 2. The [conversion to a graph algorithm](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Counting.lean#L41-L55) uses this floor and the strict gap to absorb the overhead. Thus we get the same saving in Theorem 1.1 and the same eventual coefficient ω/3 − s/7 of Remark 5.1, including sizes with remainders. [Detection](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Time.lean#L103-L110) uses the same margins.

This does not give one program with k as a new input, an effective value of ω or a certificate at the infimum. The argument requires s > 0. The [separate baseline question](../../resource-counts/Uniform.md#a-single-program-for-the-baseline) remains logically distinct.

## Reproduction

From the audit root, with Lean 4.34.1 installed, run

```sh
sh audit-dec27/fixed183/replay.sh
```

[Budget.lean](Budget.lean) checks the integer partition, the common lower bound on α, the direct bound and both grouped margins in five proofs. Inequalities are multiplied by positive denominators so the arithmetic works in a linearly ordered commutative ring. The [runner](replay.sh) rejects proof placeholders and compares [all five reports](expected.log). The application of the original multiplication and counting lemmas above was checked by source inspection. These standalone checks do not compile the upstream machine construction.
