# Note 185 · A structural discrepancy and a stronger reduction

The paper and Lean attach the same numbers of edges to different vertices. The choice is disclosed. **For the actual generator, no relabeling can turn one graph into the other.** The degrees and cut distributions reveal the difference. The two minimum costs still agree exactly.

| Report | Result |
|---|---|
| [Which graphs differ?](Attachments.md) | The second moments of bisection costs differ. In the Sparsest Cut construction, removing vertices of degree at most 11,220 leaves cores whose vertex connectivities are at least 62,944,200 versus exactly 1. All cuts below the relevant thresholds correspond. |
| [Does every cheap cubic cut come from doubling?](Clouds.md) | An explicit six-edge change proves the converse false on every exact listing. The forward equality and the rounding inequality in Lean hold. A stronger rounding argument handles all costs. |
| [How small can the parity gadget be?](Corners.md) | The exact minimum number of auxiliary vertices, and the smallest offset at that count, follow from cut inequalities. The offset can be roughly halved. |
| [Is the affine test necessary?](Tests.md) | A modified reduction drops that test, combines repeated constraint points, changes the weights and uses the cheaper gadget. The resulting approximation gaps are strictly stronger. |

## What changes in the theorem?

No step of this audit refutes the original theorems. The new reductions are separate written proofs using the PCP theorem cited and formalized upstream. They give the following sufficient gaps for this approach.

| Problem | Original excess over one | Modified excess over one |
|---|---:|---:|
| Minimum Bisection | $2^{-89}$ | $2^{-78}$ |
| Uniform Sparsest Cut | $2^{-93}$ | $2^{-80}$ |

The [last section of the cubic argument](Clouds.md#what-a-stronger-graph-promise-would-require) also transfers the bisection gap to simple 3-vertex-connected bipartite cubic graphs. There is no priority claim. Other work cited in the paper already gives much larger factors for related graph classes.

## Reproduction

Run `bash check.sh` with Python 3.10 or later, elan and Lean 4.34.1. This checks every file hash and compares four new outputs against the recorded logs. No outside Python packages or Mathlib build are needed.

* [Rounding.lean](Rounding.lean) checks the arithmetic of the cloud inequality, aggregation and gap scaling given the indicated combinatorial hypotheses.
* [attachments.py](attachments.py) checks the intersection formula, balanced edge correlations, scaled graph examples and generator arithmetic.
* [clouds.py](clouds.py) counts all half-sets of four 32-vertex examples by exact aggregation and checks 638,172 vertex-deletion sets on four modified examples.
* [constants.py](constants.py) checks parity cost profiles, finite correlation and repeated-point identities, and the exact rational comparisons for both improved gaps.

Only the named arithmetic lemmas were checked by Lean here. The graph and reduction arguments are written proofs. All source links are pinned to the audited revision.
