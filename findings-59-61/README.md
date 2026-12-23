# Findings 59–61 · What reaches the main theorems?

**All three differences can be large. The main theorems survive.** This follow-up checks [revision a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). The examples concern intermediate claims in two proofs. The authors describe the changes in their notes on [OR](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/README.md#L37-L45) and [partition rank](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/README.md#L59-L66).

## Finding 59

In a [ten-variable example](Support.md), a polynomial is nonzero on **451 of 1,024** inputs. The paper's test guarantees at least 451/1,280 of all inputs. Lean's test guarantees 451/2,048. That is a **37.5% reduction in the guarantee**, with the actual 451 inputs unchanged. The round counts as good, and no polynomial describing the same set can have lower degree. The ratio between the guarantees grows exponentially in a larger family.

The main proof works with an average. Its estimate already covers the larger losses allowed by Lean. The example itself is too common under the distributions used for the final contradiction.

## Finding 60

[Stopping the lifetime counts](Lifetimes.md) can turn a good round into a bad one. The sharp upper bound on the fraction changed is **2/31**. In the example that attains it, the best score in round 30 stays at 42. The cap breaks a tie and changes which monomial wins.

At parameters both main proofs can select, the final round by itself can change with probability **above 99.99998%**. That example requires an enormous input. The probability is bounded mathematically. The proof counts good rounds directly after capping.

### A separate test of both changes

The [shorter proof](Prefix.md) uses the paper's stricter test. It retains only the first ⌈m/2⌉ scales for large m, with enough later observations to score them identically under both experiments. A final expansion handles the remaining variables together. The same **1/3300** lower-bound constant follows. For small m, one uniform distribution suffices.

## Finding 61

The [new sampling example](Conditioning.md) preserves the entire recorded distribution even at each fixed evaluation point. For d ≥ 3, the next-to-last polynomial can reveal all of the first d−2 polynomial vectors. The uncertainty about their recorded values and expansions then drops from the maximum to zero. The example extends to a nonzero map.

The genuine experiment samples each polynomial uniformly from the permitted space. For that experiment, the extra uncertainty from dropping the hidden information totals at most **half the analytic rank** for the expansions. Keeping that term in the final inequality strengthens it. The main rank bound is preserved.

## Reproduction

From the extracted directory, use Python 3.11 or later, Bash and Lean 4.34.1 through elan.

```sh
bash check.sh
```

The [runner](check.sh) verifies [checksums](SHA256SUMS.txt) and compares four Python and four standalone Lean runs with the included logs. No upstream files are needed to run these checks.

| Report | Python check | Lean check |
|---|---|---|
| [Support](Support.md) | [Three Boolean cubes](good_round.log) | [Degree and window arithmetic](Support.log) |
| [Lifetimes](Lifetimes.md) | [630 constructions and probability bounds](cap_window.log) | [Direction, window and fraction](Cap.log) |
| [Shorter proof](Prefix.md) | [1,732,104 polynomial and lifetime combinations](prefix_cases.log) | [Observation window and constants](Prefix.log) |
| [Conditioning](Conditioning.md) | [Rank and exhaustive small-field tests](conditioning_gap.log) | [Index bounds and inverse](Blocks.log) |

The general comparisons, probability and entropy arguments, and the shorter proof are written mathematics. The Lean files check selected steps independently. This review did not recompile either complete upstream Mathlib project.
