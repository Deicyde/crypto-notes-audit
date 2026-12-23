# Note 196 · When the binomial factor vanishes

The [paper's equation (8)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/levels.tex#L14-L21) gives an upper bound bₖ ≤ 1 / C(t,k) for 1 ≤ k ≤ t. Here C(t,k) counts the ways to choose k objects from t. The [Lean comment](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Levels.lean#L53-L61) repeats the division bound without the range. The theorem underneath allows k up to n and proves C(t,k) bₖ ≤ 1. For k > t the factor vanishes, so the product inequality gives no information about bₖ.

## Four rotations of a square

Let n = 4, t = 1 and k = 2. Choose a rotation of the square uniformly among its four rotations. This distribution meets the positivity hypothesis. The difference of two independent uniform rotations is uniform again, so the [subgroup identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Subgroups.lean#L24-L26) and [positivity of symmetrization](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Fourier.lean#L85-L91) apply.

The [trace Tₗ](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L17-L20) counts the average number of fixed ordered tuples of ℓ distinct vertices. Only the identity rotation fixes a vertex. It fixes four singletons and twelve ordered pairs. Thus T₁ = 1 and T₂ = 3. In particular, T₁ ≤ 2. The [trace identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Levels.lean#L42-L46) gives

- T₁ = 1 + b₁, so b₁ = 0.
- T₂ = 1 + 2b₁ + b₂, so b₂ = 2.

The theorem gives 0 × 2 ≤ 1. The comment read across the theorem's whole range would give 2 ≤ 1 / 0, undefined in ordinary arithmetic and false under Lean's convention that real division by zero returns zero. For uniform rotations of n vertices with n ≥ 4 the same calculation gives b₂ = n − 2, which grows without bound.

**The paper has the needed restriction.** Its stated range makes the factor positive, and the [later application in Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L19-L26) assumes 4k ≤ t. The comment could give the product inequality and mention that the quotient form follows when k ≤ t.

[Exact tuple counts](note196_levels.py) · [Saved output](note196_levels.log)
