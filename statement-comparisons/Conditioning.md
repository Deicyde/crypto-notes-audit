# Note 211 · What the recorded distribution leaves out

**Two sampling procedures can have exactly the same recorded outcomes and different amounts of uncertainty once the evaluation point is revealed.** The paper and Lean both use the first procedure below. The second is a test of what can be inferred from the formal summary alone.

The [paper's equation (6.4)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L23-L49) conditions on the starting point u, the evaluation point α and the polynomials chosen later in the ordering. The [Lean sample](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Family.lean#L32-L40) stores u and the values with their first-order terms. The [summary called IsFamily](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Family.lean#L75-L87) conditions on u and the later stored values with first-order terms. This change is [documented](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/README.md#L63).

**Impact on the main theorem.** The [follow-up](https://github.com/Deicyde/crypto-notes-audit/blob/main/findings-59-61/Conditioning.md) gives an example with complete dependence hidden at a fixed evaluation point and bounds the entropy difference under the actual sampling rule.

## Two procedures

Take the zero linear map on the field of 257 elements, with one input coordinate and d = 1. This meets the [field-size and degree requirements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L5-L20) since 257 ≥ 4⁴ and B₁ = 2. Every f(t) = at+b is a solution. Choose u and α independently and uniformly, independently of f. No later polynomial is present. The recorded value and first-order coefficient are (p,a) = (aα+b,a).

1. **Paper's procedure.** Choose a and b independently and uniformly. For any fixed α, the map (a,b) to (p,a) is a bijection.
2. **Alternative.** Choose a uniformly. When a is nonzero, set b = 0. When a is zero, choose b uniformly.

In the alternative, for each nonzero a, multiplication by a permutes the field, so aα is uniform. When a = 0, b makes p uniform. In both cases all 66,049 pairs (p,a) are equally probable before α is revealed. Both give exactly the same law of (u,p,a). The zero map makes all the stage equations automatic and the rank term zero.

## Reveal the evaluation point

Measure uncertainty in field elements, using logarithms to base 257. The paper requires at least 2 units for the pair and 1 for the point in this example. When α is known in the alternative procedure, the slope a still gives one unit. There is one extra unit only when a = 0, which happens with probability 1/257.

| Information given | Paper's procedure, entropy of (p,a) | Alternative, entropy of (p,a) |
|---|---:|---:|
| u alone | 2 | 2 |
| u and α | 2 | 258/257 |

Consequently the recorded law cannot certify the stronger conditional claim about its generating process. The paper itself [explains why less conditioning is sufficient](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L46-L50). Lean's [IsSweep](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L35-L45) enforces the correct uniform choice and the [construction proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L71-L87) uses it before discarding information. The alternative fails that earlier requirement. This is a limit on reusing the summary, with no failure in the actual construction.

[Counting script](conditioning.py) · [Exact output](conditioning.log) · [Reproduction](README.md)
