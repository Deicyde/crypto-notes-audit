# Finding 58 · What changes when the messages have to come from a tree?

**The bisection guarantee survives.** The paper and Lean compare lower-bound tables. An exact distribution need not pass either test. With full input mass the Lean test implies the printed one for the same tables. A shortfall of roughly one part in a billion can change that implication.

[Normalization.md](Normalization.md) gives the precise criterion for fixed totals and checks both actual message recursions. It distinguishes replacing a table by another certificate from testing the same pair of tables. The discrepancy affects a sufficient test, with no counterexample to the graph theorem.

## A new sufficient graph size

A written construction gives the same cut bound of **0.1202 times the vertex count** for every cubic multigraph of order at least $2^{1130}$, including graphs with loops or parallel edges. The printed sufficient order is $2^{525000}$. Neither bound establishes where the guarantee first becomes true.

The proof uses the original two estimates for the ideal same-color probabilities. It realizes their entire required input law exactly with a different finite Gaussian construction, then improves the variance estimate in the transfer to finite graphs.

| Read in this order | Role |
|---|---|
| [Covariance, sections 1–2](Covariance.md) | Derive the 484 moments needed for the ideal endpoint law. |
| [Narrow](Narrow.md) | Replace section 3 of the first construction with an exact positive polynomial of degree 1,716. |
| [Covariance, sections 4–5](Covariance.md) | Factor the polynomial, use independent vertex and arc inputs, then transfer and rebalance. Use 858 for the field radius and 1,099 after 241 updates. |
| [Radius](Radius.md) | Prove that matching all 484 moments this way requires field radius at least 819, including for nonlinear local rules with isotropic covariance. |

The 819–858 interval concerns reproducing this input covariance. A rule seeking only a good bisection need not reproduce those moments.

## Reproduction

Run `bash check.sh` with Python 3.10 or newer. It verifies the hashes and replays four scripts using standard-library integer and rational arithmetic. Each must match the adjacent log. The graphs, polynomial construction, probability transfer and lower-bound arguments are written proofs. The scripts check the numerical certificates and bounds. The upstream Lean proofs of the ideal probabilities are inputs to this extension and were not rebuilt here.
