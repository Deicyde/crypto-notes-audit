# Findings 55 and 62 · What regularity changes in the grid proof

**The small-dimension estimate survives without the extra regularity assumption.** The old example with 4,096 sheets has exactly **577** independent solutions over the construction field. A different question has a striking answer. If only the successive covers must be regular, the same matrix admits every limiting normalized dimension in an entire interval.

Let $L$ be the normalized nullity limit along the high congruence chain in Note 195, before changing the coefficient field. Normalized nullity means the dimension of the solution space divided by the sheet count. The written arguments here show $L\ge4$. They do not determine $L$.

| Report | Result |
|---|---|
| [Covers](Covers.md) | For any $r$-fold refinement of the original ring with $c$ components, dimension is at most $288r+c$. This is sharp. |
| [Chains](Chains.md) | Apply the graph estimate to trace covers for all the source parameters and sharpen the bounds for the actual normal chains. |
| [Towers](Towers.md) | Every real limit in $[0,L]$ occurs with regular degree-$p$ steps when composites may be irregular. Every nonidentity word eventually fixes no sheet. A separate version allows all transitions to be irregular. |
| [Degree](Degree.md) | The extension on a full fiber can be made one degree cheaper. Interpolating four fibers then gives $L\ge4$. |
| [Exact identities](Exact.md) | For the trace index $t_j$, the actual fixed-$j$ limit is $L/t_j$ whenever $q/p\ge4h$. This includes the main choice of parameters. The switched example admits every limit from zero through $(2L-1)/4096$. |

Two distinctions matter. Regularity at successive steps need not give a cover regular over the original base. The interval result does not assert an interval for chains normal in the base group. The trace identity leaves one parameter pair, $p=3,h=9$, untreated. The alternative normal-chain construction in [Exact](Exact.md) gives $L/n$ for every positive integer $n$ at all parameter settings.

## Reproduction

Run `bash check.sh` with Python 3.10 or later. The five standalone checks use standard-library arithmetic and compare their outputs with the recorded logs. They include two rank calculations at the first noncommuting level. The all-level identities and limit arguments are written proofs. No new Lean verification of these results is claimed.
