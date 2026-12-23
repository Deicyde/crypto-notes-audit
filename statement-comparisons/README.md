# Which cases do the proofs cover?

These examples compare the papers, Lean statements and comments in [upstream revision a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). Each report links to the exact lines and separates the example from its effect on the paper. The first six involve choices the authors describe. The last two concern wording. No main theorem is refuted.

| ID | Note | What the example establishes |
|---|---|---|
| 56 | [211 · Degree cutoff](Grid.md) | The paper allows a case over four elements that the named Lean lemma excludes. All 16,384 solutions still satisfy the predicted dimension bounds as a family. |
| 57 | [177 · Unequal weights](Weighted-rows.md) | A weighted set passes. Even choosing an arbitrary nonempty subset cannot make equal weights work for the same partial row. |
| 58 | [216 · Round conditions](Round-conditions.md) | Two synthetic table sequences separate the paper's and Lean's one-round inequalities in both directions. |
| 59 | [209 · Admissibility](Admissibility.md) | The degree of a polynomial and the lowest degree needed to represent its nonzero set give growth factors 1 and 2 on the same input. |
| 60 | [209 · Lifetimes](Lifetimes.md) | The same variables can survive all 20 rounds in both experiments while the last round receives different scores. |
| 61 | [211 · Conditioning](Conditioning.md) | Two processes have identical recorded outcomes. Revealing the evaluation point leaves different amounts of uncertainty. |
| 62 | [195 · Shifting a polynomial](Shift.md) | A finite product and a polynomial agreeing with it through degree 63 have different constant terms after a shift. Only the latter is used for the identity. |
| 63 | [196 · Division by zero](Levels.md) | The quotient in a comment needs a range restriction. Four rotations of a square show why. The paper includes the restriction. |

## Reproduction

Use Python 3.11 or later and Lean 4.34.1 with its standard library. In this directory or an extracted copy of the archive, run the following commands. They write actual results to a temporary directory and compare them with the logs.

```sh
set -eu
export LC_ALL=C
shasum -a 256 -c SHA256SUMS.txt
tmp=$(mktemp -d)
for f in grid weighted_rows note216_rounds admissible round_flags conditioning note195_shift note196_levels
do
  python3 -B "$f.py" > "$tmp/$f.log"
  diff -u "$f.log" "$tmp/$f.log"
done
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Deletions.lean > "$tmp/Deletions.log"
diff -u Deletions.log "$tmp/Deletions.log"
```

The last command invoking Lean uses the elan toolchain selector. With the matching Lean executable already on the path, omit the argument beginning with `+`. A successful comparison produces no diff.

The scripts check finite cases and exact inequalities. The standalone Lean file proves the counting contradiction used in note 177 from the six position bounds and the deletion budget. The reports supply the reasoning that connects the examples to the sources, including the analytic bounds for note 216. These checks do not recompile the upstream projects.
