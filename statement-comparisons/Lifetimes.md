# Note 209 · Matching all twenty rounds can still change the last score

The [paper's experiment](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L5-L16) samples how many rounds each variable survives, with no upper limit. The [formal experiment](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Lifetimes.lean#L21-L34) caps that lifetime at m, the last round. The [authors disclose this](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/README.md#L41). Using the same draws and capping them preserves exactly which variables survive at each of rounds 1 through m. A [score used to classify a round](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L20-L34) also looks beyond it.

**Impact on the main theorem.** The [follow-up](https://github.com/Deicyde/crypto-notes-audit/blob/main/findings-59-61/Lifetimes.md) proves the sharp 2/31 limit, checks the actual main-proof parameters and gives a near-certain final-round change there. The [shorter proof](https://github.com/Deicyde/crypto-notes-audit/blob/main/findings-59-61/Prefix.md) avoids scoring affected rounds.

## One variable

Take P = 1 + x, κ = 1 and m = 20, so the degree is exactly at the allowed limit. Give x lifetime 21. In both experiments x survives every observed round. At round 20 the [durability](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Score.lean#L22-L35) of the monomial x is 1 if it survives one more step and 0 otherwise. Its score is one plus this number. The constant monomial has score zero, so x wins in both cases. The [winning monomial must have positive durability](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Score.lean#L73-L88) for the round to count as good in this example.

| Lifetime used | Variables present in rounds 1–20 | Score at 20 | Is round 20 good? |
|---|---|---:|---|
| 21 | x throughout | 2 | Yes |
| 20 after capping | x throughout | 1 | No |

## How often can this happen?

The two classifications differ for a single variable precisely when the original lifetime reaches 21. This has probability (2⁻²⁴)²¹ = 2⁻⁵⁰⁴. For the degree-one polynomial 1 + Σ xᵢ, the classifications differ exactly when **at least one** lifetime reaches 21. Independence gives probability 1 − (1 − 2⁻⁵⁰⁴)ⁿ. At the theoretical size n = 2⁵⁰⁸ this exceeds 1 − exp(−16), hence 99.99998%. The [check](round_flags.py) uses a rational bound for that estimate and exhausts 9,680 two-variable round comparisons. It does not simulate that enormous input.

Only the final round changes for this family. The [deterministic count of bad rounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Score.lean#L116-L125) allows arbitrary lifetime assignments. The [probability proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds.lean#L53-L66) uses the capped experiment consistently, and both versions still meet the guarantee of at least 18 good rounds out of 20. This is a difference in an intermediate random event.

[Exact output](round_flags.log) · [Reproduction](README.md)
