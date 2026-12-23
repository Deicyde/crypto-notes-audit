# Note 211 · A four-element field that the paper permits

**The paper's Lemma 5.2 covers an example that the corresponding Lean theorem cannot take as input.** The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/solutions.tex#L24-L29) permits an even degree cutoff B up to the field size Q. The [Lean theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L107-L115) requires 2B ≤ Q. The authors [disclose the change](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/README.md#L61-L62) and [supply the extra assumption where they use the lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L86-L96).

**Impact on Theorem 1.1.** The [follow-up](https://github.com/Deicyde/crypto-notes-audit/blob/main/findings-56-58/Rank.md) checks every use of the lemma in the main proof and shows how a smaller grid recovers the full printed range. For this example, 64 solutions already meet both lower bounds.

## An excluded case

Work over the field with four elements. Take one variable t, three columns, η = 1, B = Q = 4 and the one-row matrix L = [t, 1, 1]. The maximum entry degree is 1, exactly the paper's limit ηB/(4d) for d = 1.

| Test | Required here | Result |
|---|---|---|
| Paper | 2 ≤ 4 ≤ 4 and B even | Pass |
| Lean theorem | 8 ≤ 4 | Fail |
| [Underlying grid step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L82-L86) with entry degree δ = 1 | 5 ≤ 4 | Fail |

Lowering B does not help for this L. Its degree-one entry forces B ≥ 4 when η ≤ 1, while the Lean hypothesis forces B ≤ 2.

## Why the extra room matters

The [alternative proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L7-L13) evaluates products Lf on a grid. Take the allowed degree-bounded **input** f = (t³, −t, 0). Then

> Lf = t⁴ − t.

This is a nonzero polynomial. It evaluates to zero at all four field elements, since a⁴ = a for each of them. Thus, even checking the whole field cannot distinguish this product from the zero polynomial. The vector is **not** a solution of Lf = 0 as a polynomial identity. Its purpose is to show what the grid loses on the space of products.

## Checking both conclusions separately

A genuine solution has the form (x, y, −tx−y), with x of degree at most 2 and y of degree at most 3. The first degree bound is necessary to avoid a fourth-degree term. That leaves seven coefficients, giving 4⁷ = 16,384 solutions. L has rank one at every point.

The [checker](grid.py) examines every solution at each of the four points. It keeps the ordinary value and then the [value together with its first-order term](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/taylor.tex#L7-L11), using e² = 0. The counts are the same at every point, so the dimensions are also their own averages.

| Quantity | Distinct outputs per point | Dimension over this field | Paper's lower bound |
|---|---:|---:|---:|
| Value at a | 16 | 2 | 1 |
| Value at a + e | 256 | 4 | 2 |

Both claimed bounds hold. The example isolates a loss of scope in the intermediate formal statement. The paper uses a separate [generic-rank argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/solutions.tex#L31-L41) to count equations, and the later Lean proof uses parameters inside its narrower range.

[Exact output](grid.log) · [Reproduction](README.md)
