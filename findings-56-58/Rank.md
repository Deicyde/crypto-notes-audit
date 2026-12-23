# Finding 56 · Recovering the full range of Lemma 5.2

**The main theorem is unaffected. The proof always works over a field at least 64 times as large as the stricter bound requires.** The [paper's Lemma 5.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/solutions.tex#L24-L29) permits a degree cutoff B up to the field size Q. The [Lean theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L107-L115) requires 2B ≤ Q. The authors [disclose this restriction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/README.md#L61-L62). The missing cases remain a difference in the reusable lemma.

The [earlier trace](https://github.com/Deicyde/crypto-notes-audit/blob/19ff4a5cbb110f0975c19351330815c4dcce83a1/proof-followups/finding-56/README.md) established the margin in Theorem 1.1. Here is a stronger result about **the lemma itself**. The grid argument works over the full range in the paper if we count a smaller set of solutions first. Every solution we keep still counts toward both required lower bounds.

## Every call has room to spare

Write d = k−1 ≥ 1. The only invocation of `solutions_nearly_fill` in this note is in [the construction of a random family](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L86-L117). The construction uses the [cutoffs from the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L12-L20), with [Lean numbering the positions from zero](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Degrees.lean#L11-L18). The largest cutoff is

> B₀ = 2 · (d² · 2^(d+5))^(d−1).

Use the [same elementary estimate as the source](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Degrees.lean#L46-L60), d² ≤ 2^(d+1). It gives d² · 2^(d+5) ≤ 4^(d+3). Keeping the constant in the exponent gives

> 2Bᵢ ≤ 2B₀ ≤ 4^(1+(d+3)(d−1)) = 4^((d+1)²−3).

The construction requires Q ≥ 4^((d+1)²). Thus Q ≥ 64 · (2Bᵢ) at every position. The factor 64 is sharp **for this schedule and threshold**. At d = 1 the single cutoff is 2, the required size 2B is 4, and the threshold is 256. The [standalone Lean check](Cutoff.lean) proves this bound for all d ≥ 1 and checks equality in that case.

## What happens over a small field?

The [two parts of Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Statements.lean#L22-L34) take different routes. Q above means the size of the field in which the construction runs.

* **Large-field conclusion.** The [halving step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L29-L36) uses the [random family](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L121-L123). The [map bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Repeat.lean#L26-L45) calls halving with the required size hypothesis. The [final proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Main.lean#L21-L26) gets that hypothesis from the theorem statement.
* **Every finite field.** For a base field of size q, the [map proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Repeat.lean#L47-L64) chooses an [extension of degree 2k²](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Extension.lean#L42-L54). Its size q^(2k²) is at least 4^(k²). The argument applies the large-field bound there and includes the cost of returning to the original field in the constant. The [main proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Main.lean#L15-L19) then applies that estimate. The [exponential-constant variant](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Multiplication.lean#L170-L190) makes the same field choice.

For example, starting with four elements and k = 2 gives a working field of size 4⁸ = 65,536. The cutoff in this call is 2. The combination Q = B = 4 from finding 56 never arises.

## Recovering the whole printed range

The original [paper proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/solutions.tex#L31-L47) uses a generic-rank argument to count equations. The Lean proof [counts products by evaluation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L82-L105). At the original cutoff, product evaluation can lose information. A smaller solution space suffices because the desired conclusions are **lower bounds** independent of B.

Take δ = ⌊ηB/(4d)⌋. The integer degree of each entry in each variable is at most δ, and 4dδ ≤ ηB. The paper assumes 0 < η ≤ 1, B even and 2 ≤ B ≤ Q. Put C = B−2δ. The following argument uses the existing proof's intermediate estimates directly.

1. **Fit the product grid.** We have 4δ ≤ B, so C is positive and even, C ≥ B/2 and C+δ ≤ B ≤ Q. The product count applies at C. The proof does not invoke the narrower public lemma at C.
2. **Keep the same error.** From 2dδ ≤ ηB/2 ≤ ηC, we get (1+δ/C)^d ≤ 1+2dδ/C ≤ 1+η. The first inequality follows by induction under 2dδ ≤ C. The [Lean file](Cutoff.lean) checks the needed integer inequalities after clearing denominators.
3. **Count the solutions.** Let N_C be the space of polynomial vectors of degree below C in each variable solving Lf = 0, with n columns of L and mean evaluated rank ρ. The product count gives dim N_C ≥ nC^d − (C+δ)^d ρ ≥ C^d · (n−(1+η)ρ).
4. **Apply the two grids.** Use the [grid estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L60-L75) with side lengths C and C/2, as in the [two existing interpolation steps](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L131-L139). Dividing by C^d and (C/2)^d gives precisely the printed lower bounds for ordinary values and first-order values, respectively.
5. **Return to B.** The [solution spaces are nested](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L24-L42). At every point, the images of N_C under either evaluation are subspaces of the corresponding images of N_B. Taking dimensions and averages preserves both lower bounds.

This proves the two conclusions for the printed range. It bypasses the intermediate dimension estimate at B and requires injectivity only on the smaller product space.

## Replay of the four-element example

Take L = [t,1,1], d = η = δ = 1 and B = Q = 4. Then C = 2. The [enumeration](grid_cutoff.py) counts distinct product evaluation tables and all solutions. For each field point, the first-order value records both the value and its linear term after substituting t+e with e² = 0.

| Cutoff | Products | Distinct evaluation tables | Solutions | Dimension of values | Dimension of first-order values |
|---|---:|---:|---:|---:|---:|
| 2 | 64 | 64 | 64 | 2 | 3 |
| 4 | 1,024 | 256 | 16,384 | 2 | 4 |

The required dimensions are at least 1 and 2. Just 64 of the 16,384 solutions suffice to establish both. At the larger cutoff, the nonzero product t⁴−t still evaluates to zero everywhere. The smaller-space argument avoids that obstruction.

[Enumeration output](grid_cutoff.log) · [Lean output](Cutoff.log)

The linear-algebra argument above is a written proof. The standalone Lean file checks the numerical margin, the reduced cutoff and its growth inequality. The upstream Lean statement still requires 2B ≤ Q. [Reproduction instructions](README.md#reproduction).
