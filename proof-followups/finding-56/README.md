# Finding 56 · Does the narrower lemma affect Note 211?

**No. Every use in the main proof has at least 64 times the field size the Lean lemma requires.** This holds for every number of arguments, including the case of two, where the factor 64 is attained. The field in this comparison is the one used **at the lemma call**. The main result still covers every finite base field.

## The excluded example versus the actual call

The [paper's Lemma 5.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/solutions.tex#L24-L29) allows a degree cutoff B as high as the field size Q. The [Lean theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L107-L115) requires 2B ≤ Q. The [authors disclose the difference](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/README.md#L61-L62). The [original example](https://github.com/Deicyde/crypto-notes-audit/blob/f92afb8fdd8b540dd6fca5fbf93e7c80a164cc06/statement-comparisons/Grid.md) shows why the additional room matters when evaluating products on a grid.

| Case | B | Minimum Q in Lean | Q used | Result |
|---|---:|---:|---:|---|
| Standalone example over four elements | 4 | 8 | 4 | Excluded |
| Two arguments, two-element base field | 2 | 4 | 256 | 64 times the minimum |
| Two arguments, four-element base field | 2 | 4 | 65,536 | 16,384 times the minimum |

The last row concerns the main proof on a four-element base field. It does not convert the excluded matrix example into a proof of the full lemma. The choice of cutoff and polynomial system both come from the main proof's construction.

## Why the factor 64 holds for every step

Write k ≥ 2 for the number of arguments and d = k−1. [The paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L5-L20) and [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Degrees.lean#L11-L18) use the same cutoffs after adjusting the index to start at zero. Put R = d² · 2^(d+5). Then Bᵢ = 2R^(d−1−i) for 0 ≤ i < d. The largest cutoff is the first one.

Since d² ≤ 2^(d+1), we have R ≤ 4^(d+3). Hence

> 64 · (2Bᵢ) ≤ 4⁴ · (4^(d+3))^(d−1) = 4^((d+1)²) = 4^(k²) ≤ Q.

The equality uses 4 + (d+3)(d−1) = (d+1)². At d = 1, the sole cutoff is 2, and 64 · 4 = 256. [Room.lean](Room.lean) proves the inequality for every d ≥ 1 and every index, proves the extension-field version and verifies equality in the smallest case. The authors [prove the sufficient bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Degrees.lean#L46-L60) without needing to record the extra factor.

## Where the assumption enters and leaves

1. **One direct call.** The [construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L86-L96) invokes the lemma for each step and each supported outcome. Its field-size argument depends only on the index and the lower bound on Q. The [sum of later cutoffs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Degrees.lean#L62-L86) bounds the entry degree δ. In particular δ ≤ B, so the [internal product grid](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L117-L130) has B+δ ≤ 2B ≤ Q. The excluded example cannot arise through a rare random choice.
2. **Large fields.** The random family feeds [one halving step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L29-L36), then [the large-field rank bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Repeat.lean#L26-L45). The [large-field part of Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Statements.lean#L29-L34) already assumes the threshold 4^(k²).
3. **All fields.** For a base field of size q ≥ 2, the [general proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Repeat.lean#L47-L64) first chooses an [extension of degree 2k²](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Extension.lean#L42-L54). Its size is q^(2k²) ≥ 4^(k²). The proof accounts for both rank changes when it returns to the base field, within the stated constant (2k)^(2k). The [paper uses the same extension](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/finish.tex#L41-L47). No extra enlargement is needed for Lean's condition.
4. **Other constant.** [Proposition 7.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Multiplication.lean#L170-L190) uses the same extension size. The [three final statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Main.lean#L15-L31) all follow through one of these routes.

Finding 56 remains a scope limit for someone reusing Lemma 5.2 on its own. No change to the field range or constants of the main theorem follows from it.

## Reproduction

Use Lean 4.34.1 with its standard library and Python 3.11 or later. The commands compare fresh output with [the Lean log](Room.log) and [the Python log](parameters.log).

```sh
set -eu
out=$(mktemp -d)
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Room.lean > "$out/Room.log"
diff -u Room.log "$out/Room.log"
python3 -B parameters.py > "$out/parameters.log"
diff -u parameters.log "$out/parameters.log"
```

[parameters.py](parameters.py) independently checks integer inequalities at 8,128 steps for k from 2 through 128. Optionally pass the directory `notes/000211-partition-rank-vs-analytic-rank` from revision `a9d52cd52f439085d5bcb306a8c318cd258878e9` as its argument. This also compares the two degree formulas and checks the locations of the relevant names in the Lean sources.

The standalone Lean proof covers the parameter arithmetic. The source trace connects it to the theorem. The optional scan is a text check. These checks do not recompile the upstream project or establish every case of the paper's wider lemma.
