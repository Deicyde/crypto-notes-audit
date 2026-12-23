# Findings 56 and 61 · The exact grid bound and the information lost in the sweep

**The original rank theorem survives.** The missing size hypothesis matters for one intermediate estimate. The two choices of what to reveal can change the measured entropy even under the exact sampling process in the paper.

| Question | Answer |
|---|---|
| [How much does the grid lemma lose?](Grid.md) | The best universal coefficient for all three inequalities is $\max(1+\delta/B,Q/(Q-\delta))^d$. The two terms explain exactly where the shorter product estimate stops working. |
| [Can the two entropy calculations differ on real samples?](Sweep.md) | They agree for maps with one or two arguments. At three arguments and above they can differ for both the value and its collection of derivatives. Revealing the point alone costs nothing. |
| [How large can that difference be?](Sharp.md) | The per-stage suprema are sharp under the original sampler. Allowing dimensions to grow, the worst total entropy increase for the derivative data, divided by analytic rank, approaches $1/32$ as arity grows. |
| [What about the final rank bound?](Exponent.md) | The written argument gives partition rank at most $16^k$ times analytic rank for every finite field and $k\ge2$. When the field has at least $k$ elements it also gives a factor $k^6 2^k$. |

The entropy examples measure the difference between two ways of conditioning on the same experiment. They do not contradict either lower bound. The improved rank estimates use a separate written argument and carry no priority claim.

## Reproduction

Run `bash check.sh` with Python 3.10+, elan and Lean 4.34.1. It verifies file hashes, four Python logs and [the Lean arithmetic log](Lean.log). The [Lean certificate](Constants.lean) checks 62 small-arity comparisons and two auxiliary inequalities using Std. The general linear algebra, probability and field-extension proofs are written arguments. These checks do not rebuild the upstream project.
