# Finding 61 · The missing information can determine whole polynomials

**The main theorem survives.** A different sampler can reproduce everything that Lean records, even at each fixed evaluation point, while the information omitted from the record determines the first d−2 polynomial vectors exactly. Under the authors’ actual sampling rule there is a much stronger safeguard. Across all steps, dropping the extra information increases the entropy of the recorded expansions by at most half the analytic rank. The proof already has room for that amount.

## What the proof knows

Use the paper’s indexing from 1 to d. Write n for the dimension of each argument after padding, r for the analytic rank, and Q for the field size. Measure entropy in field elements, using logarithms to base Q. A [jet](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/taylor.tex#L7-L12) is the expansion at α+e with each eⱼ² = 0. Each coordinate has 2ᵈ coefficients, one per subset of variables. The constant coefficient is the value at α.

The [paper’s equation (6.4)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L23-L50) gives lower bounds after revealing Yᵢ = (u, α, later polynomials), where “later” means indices greater than i. Lean’s [IsFamily](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Family.lean#L75-L87) reveals Zᵢ = (u, later jets). The authors [describe this difference](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/README.md#L61-L64). Zᵢ is a function of Yᵢ, so forgetting the extra information can only increase conditional entropy.

## A complete loss of conditional entropy

Start with the zero map, d ≥ 3 and any field meeting [Q ≥ 4^((d+1)²)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L5-L20). Every polynomial vector within the degree limits solves the stage equations. In the genuine experiment, the vectors are independent and uniform in those spaces. At any fixed α, all jets are independent and uniform. Indeed, even the terms of degree at most one in each variable already map bijectively to the jet space. Substitution by α+e on these terms has inverse substitution by t−α on their square-free representatives.

For a different experiment keep the same uniform starting point u and independent uniform α. Sample the last two polynomials exactly as before. Read earlier polynomials directly out of the next-to-last one.

- Let A₀ be the terms of f₍d−1₎ with exponent 0 or 1 in each variable.
- For 1 ≤ i ≤ d−2, take the terms whose first exponent is 2i or 2i+1 and whose other exponents are 0 or 1. Remove the common factor t₁^(2i) and call the result Aᵢ. Set fᵢ = Aᵢ.
- The selected blocks are disjoint. The largest first exponent is 2d−3, below [the cutoff](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Degrees.lean#L14-L18) B₍d−1₎ = 2d²·2^(d+5). Thus all Aᵢ are independent uniform vectors of polynomials of degree at most one in each variable. All earlier cutoffs admit them.

Fix α and the unused coefficients in f₍d−1₎. The earlier jets recover A₁ through A₍d−2₎ by the inverse substitution above. Subtract their contributions and the fixed remainder from the jet of f₍d−1₎. What remains recovers A₀. This is a bijection, so the entire recorded joint distribution is the same as in the genuine experiment, conditional even on α. The last polynomial is independent of these blocks in both experiments.

For every i ≤ d−2, Yᵢ includes the whole polynomial f₍d−1₎. In the alternative experiment that polynomial directly gives fᵢ. The following values are exact for each such i.

| Quantity | Authors’ experiment | Alternative |
|---|---:|---:|
| Entropy of the value given Zᵢ | n | n |
| Entropy of the value given Yᵢ | n | 0 |
| Entropy of the jet given Zᵢ | 2ᵈn | 2ᵈn |
| Entropy of the jet given Yᵢ | 2ᵈn | 0 |

The gap reaches the maximum possible for both quantities. Revealing α alone in addition to Zᵢ would leave both entropies unchanged in this example. The information is in the later polynomial coefficients.

**Nonzero map.** Add one coordinate to every argument and use F(x₁,…,x_d) = (∏ⱼ xⱼ[1], 0,…,0), the product of the first coordinates followed by zeros. Run the authors’ experiment on the first coordinates. The remaining n coordinates are unconstrained at every step. Their starting points and polynomial choices factor independently from the first coordinates under uniform sampling. Apply the alternative construction only to these free coordinates. The recorded distribution stays identical conditional on α, and the same entropy losses of n and 2ᵈn hold given Yᵢ. The first coordinates contribute equally in both experiments. Since the system rank is at most one, taking n ≥ 2 also makes the alternative fail both printed lower bounds at these steps.

## How much can the actual experiment lose?

The [uniform step in IsSweep](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L35-L45) excludes the alternative. The [construction proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L71-L117) computes entropy under the more informative conditioning before using the weaker one. The rank and defect arguments never try to recover a hidden polynomial from a jet.

For the genuine experiment, let Δᵢ be the jet entropy given Zᵢ minus that given Yᵢ. Write ρᵢ for the expected rank of the evaluated linear system and η = 1/(d·2^(d+2)). The following two bounds quantify the difference.

1. **Per step.** Given Zᵢ, the jet lies in the kernel of the [stage matrix](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Family.lean#L47-L71) over the jet algebra. If its constant matrix has rank h, an h-by-h minor with nonzero constant determinant stays invertible. The nonconstant part is nilpotent, so a finite geometric sum gives the inverse of any element with nonzero constant term. Hence n−h free coordinates determine all the others, giving at most Q^(2ᵈ(n−h)) possible jets. Averaging and subtracting (6.4) gives **0 ≤ Δᵢ ≤ 2ᵈηρᵢ**. The ordinary kernel gives the analogous bound ηρᵢ for the value. By [the rank bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Ranks.lean#L40-L62), ρᵢ ≤ 2r, so the sums are at most **r/2** for jets and **r/2^(d+1)** for values.
2. **In the final inequality.** Let ρ = ∑ρᵢ and Δ = ∑Δᵢ. The [chain rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Defect.lean#L21-L37) gives H(all jets | u) ≥ 2ᵈ(dn−(1+η)ρ) + Δ. Carry this stronger lower bound through the [upper bound from counting deformations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L90-L110). With s the Jacobian rank and t the defect, the result is

   > Δ + (2ᵈ−1)(E s − ρ) + E t ≤ 2ᵈηρ ≤ r/2.

   All three terms on the left are nonnegative. Dropping Δ gives precisely the inequality used to [halve the remaining rank](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L29-L57). No extra error term or change to the constants is needed.

The point bound is used with [still less information](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Ranks.lean#L24-L48), namely the earlier starting coordinates and the later values. The jet bound is summed in [the defect calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Defect.lean#L39-L58). These two uses depend only on the recorded law. [Repeating the halving argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Repeat.lean#L26-L64) then yields the [main results](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Main.lean#L15-L26). The stronger claim about the hidden choices cannot be inferred from the summary alone.

## Reproduction

Run `python3 -B conditioning_gap.py` and `lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Blocks.lean`. The [Python check](conditioning_gap.py) verifies full rank at four points over a prime field above the required threshold for d = 3, n = 1. It holds the unused terms fixed. It also exhausts the two selected blocks at every point over the two-element field as a separate algebra test. [Python output](conditioning_gap.log).

The [standalone Lean proof](Blocks.lean) checks the block indices, the degree limit and the general inverse of the triangular map assuming invertible substitutions and translations. [Lean output](Blocks.log). The substitution argument, probability calculation, entropy bounds and connection to the main theorem are written proofs.
