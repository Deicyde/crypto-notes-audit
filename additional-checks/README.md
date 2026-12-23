# Additional checks on notes 185, 192 and 195

These checks use the [upstream source at a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). Each report separates the statement under review from the behavior of the authors' construction.

| Note | Finding | What was checked |
|---|---|---|
| [185 · Sampling pairs](Pair-sampling.md) | A perfectly uniform pair from a random equation can coexist with a change in cut cost. | Exact arithmetic with small examples and a synthetic distribution matching the paper's equation lengths and frequencies. The paper's formal proposition uses the needed weighting. |
| [192 · Padding](Padding.md) | For x⁶⁴ the literal recipe specifies at least 2⁶⁵−1 candidate names. | Lean verifies a replacement returns the same ordered list for every input. The theorem promises computability without a time bound. |
| [195 · Ring covers](Graph-covers.md) | A connected 4,096-sheet example falls outside the formal statement about further covers. | The permutation test verifies the omitted case. The paper's dimension argument still applies. |

The [extra three-vertex check](Graph-covers.md#a-label-on-a-missing-edge-changes-boundedness) extends existing finding 49 to a missing edge between distinct vertices. It counts once. No main theorem is refuted here.

## Reproduction

Use Python 3.11 or later and Lean 4.34.1 with its standard library. From this directory, run the commands below. No external Python packages, Mathlib or upstream checkout are required.

```sh
set -eu
shasum -a 256 -c SHA256SUMS.txt
for f in pair_sampling note195_ring
do
  python3 -B "$f.py" > "$f.actual"
  diff -u "$f.log" "$f.actual"
done
for f in Padding Note195
do
  lean -j1 -DautoImplicit=false "$f.lean" > "$f.actual"
  diff -u "$f.log" "$f.actual"
done
```

The two Lean files are independent models. Their final commands print the axiom dependencies of the checked results. The mathematical arguments that connect each example to the upstream definitions are in the reports. The Python scripts use exact arithmetic or finite enumeration and fail if assertions are disabled.
