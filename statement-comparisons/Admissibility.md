# Note 209 · A growth factor of one or two

**For the same polynomial and the same lifetimes, the paper gives X₁ = 1 and the Lean definition gives X₁ = 2.** The authors [describe the change in Definition 5.5](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/README.md#L41-L42). The example isolates its effect without changing any lifetime.

**Impact on the main theorem.** The [follow-up](https://github.com/Deicyde/crypto-notes-audit/blob/main/findings-59-61/Support.md) finds a difference in a good round even for a minimum-degree polynomial. The resulting loss is already covered by the average used in the main proof.

## Two degree tests

A polynomial's support on a Boolean cube is the set of inputs where it is nonzero. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L65-L79) limits the degree of every derivative contributing to a union. The [Lean predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Unions.lean#L67-L77) asks whether the union itself can be the [support of any polynomial of low enough degree](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Facts.lean#L142). Different polynomials can be nonzero on exactly the same inputs.

Take κ = j = b = 1, m = 80 and lifetimes (2,1,1,1). Set

> Q = (1 − x₁)(1 + x₂x₃x₄).

All four variables survive to round 1. The polynomial is nonzero at the origin and its degree 4 meets the [input limit](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L9-L16) of 80/20. Each specified lifetime has positive probability and is below the cap.

## Follow the two tests

1. In the [paper's notation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L42-L51), the variables lost at step b = 1 form R₁ = {1}. None survive to U₂. The only possible differentiation set is empty, so the sole derivative is Q. The minimum in the criterion for this set is 1. Thus D* = 1 and the two values in the window are 0 and 1.
2. For both values the degree limit is 3, but Q has a nonzero degree-four term. Neither value qualifies. The [paper's empty-case rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L77-L79) gives X₁ = 1.
3. Lean [shifts the index by κb and stops at zero](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Unions.lean#L10-L12). Here the only index giving a nonempty union is 0. The union is the eight points with x₁ = 0, since the second factor of Q is always 1 or 2. The polynomial 1−x₁ has exactly that support and degree 1. This passes the formal test.
4. Allowing x₁ to vary freely expands the set from 8 to 16 points. Hence [maxGrowth](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Loss.lean#L25-L26) is 16/8 = 2, and the [logarithm used in the proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Loss.lean#L75-L80) is log 2.

The [check](admissible.py) reconstructs the multilinear coefficients from all 16 inputs and enumerates the expanded set. The comparison fixes Q at the intermediate step. [Theorem 5.1 in Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds.lean#L48-L65) starts from a support and can choose a representative. The example does not say that every such choice doubles the factor or that the expected bound fails.

[Exact output](admissible.log) · [Reproduction](README.md)
