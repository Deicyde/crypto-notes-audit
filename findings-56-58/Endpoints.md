# Finding 58 · How much margin reaches the graph theorem?

**The formal proof has enough margin using its own numbers.** Its two same-color bounds alone also suffice for the 0.1202 result. The second calculation below drops the two single-vertex estimates and bypasses Proposition 7.1. It still needs valid bounds for the two same-color events.

## What actually enters the proof

[Lean reaches a lower bound for round 240](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run.lean#L16-L53) and uses a final edge calculation for the colors at round 241. The [integer bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run/Numbers.lean#L13-L27) are in ten-millionths. Lean multiplies them by [κ², with κ = 1−2·10⁻⁹](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Grid.lean#L18-L23), then [rounds down](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run.lean#L55-L77). The [paper's numbers](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L142-L153) are shown for comparison. Each entry is a lower bound.

| Ideal coloring event | Paper (7.11) | Lean before κ² | Lean after κ² and rounding |
|---|---:|---:|---:|
| One red vertex | 0.5000012 | 0.5000008 | 0.5000007 |
| One blue vertex | 0.4999982 | 0.4999977 | 0.4999976 |
| Two red ends | 0.4599423 | 0.4599419 | 0.4599418 |
| Two blue ends | 0.4599393 | 0.4599387 | 0.4599386 |

The [paper replay](paper.log) reproduced the first column. The [additional Lean checks](Exact.lean) establish equality for the four integers in the middle column after the program’s division and rounding down. These are exact outputs of that calculation. The actual probabilities may be higher. The gaps between columns do not isolate the effect of any one change to the recurrence.

To pass from the ideal coloring to the finite local rule `minSumRule (2 ^ 18) 241`, [the proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule.lean#L44-L57) subtracts at most [10⁻¹² per event](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Truncation.lean#L102-L113). The required radius check for an edge is 1 + 241 ≤ 300. Using the last column gives the following exact bounds.

| Quantity | Bound from the four events | [Proposition 7.1 limit](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L72-L78) | Margin |
|---|---:|---:|---:|
| Cut probability ν | 0.080119600002 | 0.08012 | 0.000000399998 |
| Absolute bias ε | 0.000002400001 | 0.00001 | 0.000007599999 |

An edge is cut unless both ends are red or both are blue. Thus ν is at most 1 minus the two pair lower bounds, plus 2·10⁻¹². The red probability lies between the red lower bound and one minus the blue lower bound, with the truncation allowance on each side. The larger distance to 1/2 gives ε.

[Theorem 6.4](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L38-L42) bounds cut edges per vertex by

> 3ν/2 + ε + 2ᴿ/√N + 2/N, with R = 2¹⁸ + 241 = 262,385.

[Lean's actual route](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L104-L121) uses the looser Proposition 7.1 limits. The [last step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L129-L131) uses 17 because 2(R + 17 + 2) = 524,808 ≤ 525,000. It gives 0.12019 + 2⁻¹⁷ = **0.12019762939453125**. This leaves **0.00000237060546875** below 0.1202. The [multigraph and simple-graph conclusions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Main.lean#L16-L23) use this same result. The [simple-graph conversion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/SimpleGraphs.lean#L42-L47) preserves the number of cut edges. The separate stars-and-pairs proposition is not a premise of Theorem 1.1.

## An independent route using only the two pair bounds

Use the same finite local rule whose locality is established [here](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule.lean#L44-L50). Let a and b be the **actual** probabilities of two red and two blue ends. Both endpoints have the [same red probability](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Background/LocalRules.lean#L22-L28) p. The expected number of red ends is 2p, and also 2a + (1−a−b). Thus 2p−1 = a−b. Using the [absolute bias](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Definitions.lean#L74-L81),

> ν = 1−a−b, ε = |a−b|/2.
>
> 3ν/2 + ε = max(1.5−a−2b, 1.5−2a−b).

Both expressions inside the maximum decrease as either probability increases. This matters because individual lower bounds cannot in general be subtracted to bound an absolute difference. Substituting a ≥ 0.459941799999 and b ≥ 0.459938599999 in the **combined** expression gives **3ν/2 + ε ≤ 0.120181000003**. This argument uses neither single-vertex number. It does not establish the separate bias limit in Proposition 7.1.

At N ≥ 2⁵²⁵⁰⁰⁰ the two remaining terms in Theorem 6.4 sum to at most 2⁻¹¹⁵ + 2⁻⁵²⁴⁹⁹⁹ < 10⁻³⁴. The same premises therefore even imply a bound of **0.120182 N**. At N ≥ 2⁵²⁴⁸⁰² the correction is at most 2⁻¹⁶ + 2⁻⁵²⁴⁸⁰¹, still enough for 0.1202 N. These are consequences of the published inequalities calculated in this audit.

**Sensitivity.** Reduce both pair lower bounds by another 0.000006 each and leave everything else unchanged. The resulting cut bound, 0.080131600002, misses Proposition 7.1's target. Yet the combined coefficient increases by only 3 · 0.000006 to 0.120199000003. It still works at the stated graph size. Reducing both by 0.0000064 would exhaust this particular calculation. That would mean the numbers alone no longer suffice. It would say nothing about the truth of the graph theorem. This test does not assume a per-round error or multiply an error by 240.

## Verification scope

[Exact arithmetic](endpoint_budget.py) · [Output](endpoint_budget.log) · [Standalone Lean calculation](EndpointBudget.lean) · [Axiom report](EndpointBudget.log)

Run `python3 -B endpoint_budget.py` to check the arithmetic. Optionally pass the path to the upstream note directory as the first argument to check the source constants. Run `lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false EndpointBudget.lean` to check the pair identity and budget for integer counts with a common denominator divisible by 10¹². The real-probability argument is above. These two checks take the event bounds as premises. The separate [Lean replay](numerical.log) recomputes the upstream numerical checks. See [how to run it](README.md#reproduction).
