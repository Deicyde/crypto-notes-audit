# Finding 63 · The missing levels can be huge before the walk doubles

**The omitted range in the comment matters even for walks meeting every hypothesis of Theorem 1.3.** In an explicit family the first level beyond the range can exceed 99,999,999. After doubling, *all* levels beyond the range together contribute less than 1/n¹⁰⁰⁰⁰⁰ to the trace the proof uses. The diameter theorem survives.

A separate calculation nearly determines the best possible bound in [Theorem 1.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Statements.lean#L68-L72). For n and t past the stated threshold with 3t ≤ n, let r be the paper's t′. The largest collision statistic attainable by multiplying two independent walks that each mix t points lies in

> **1 + r/t² < maximum ≤ 1 + r/t² + 1/n²⁰⁰⁰.**

One pair attains 1 + r/t². A second pair beats it by changing only the first two levels above t. Thus the missing levels genuinely affect the optimum. The paper proves the upper bound 1 + 3/t. Here r ≤ 41t/40. The stronger estimates below are deductions in this audit, using the authors' earlier trace estimates.

## What is missing from the comment?

Write Tᵢ(ν) for the [expected number of ordered i-tuples of distinct points fixed by a random permutation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L18-L24). For a [positive definite law](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Fourier.lean#L83-L91), the [level traces](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Levels.lean#L16-L30) bₖ are nonnegative. [For 2i ≤ n](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Levels.lean#L42-L61),

> Tᵢ = 1 + ∑_{k=1}^i C(i,k)bₖ.

When Tₜ ≤ 2 and 2t ≤ n this implies C(t,k)bₖ ≤ 1 for every 1 ≤ k ≤ n. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/levels.tex#L14-L21) states the division form only for k ≤ t. The Lean comment omits that qualification. In ordinary arithmetic division by zero is undefined. Lean's real division returns zero, so the extended claim would require bₖ = 0 for k > t.

Here is the complete classification in Lean's stated index range.

- For 1 ≤ k ≤ t the quotient follows because C(t,k) > 0.
- For t < k < n it can fail at **every** index simultaneously, as shown below.
- At k = n ≥ 1 it holds under Lean's zero convention alone. Every partition has at least one cell in the first row, so there is no level n. For n = 0 there is no index to test.

## One walk that breaks every extra quotient

Let U be uniform on the symmetric group and I the point mass at the identity. Write (n)ᵢ for n(n−1)⋯(n−i+1). If t ≥ 1, set w = 1/((n)ₜ−1) and take

> μ = (1−√w)U + √w I, ν = (1−w)U + w I.

Here 2t ≤ n ensures 0 < w ≤ 1. Each law is symmetric under inversion. Uniformity absorbs convolution with any law, so ν is the law of g⁻¹g′ for independent μ draws. This proves positivity and makes [the collision statistic of μ](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L33-L36) equal to Tₜ(ν). Uniform permutations fix one t-tuple on average and the identity fixes all (n)ₜ. Thus **Tₜ(ν) = 2**. For t = 0 use μ = ν = I and T₀ = 1.

For each 1 ≤ k < n, the partition with first row n−k and k further rows of length one supplies a positive-dimensional summand at the identity. Thus bₖ(I) > 0. Since U also has nonnegative levels, bₖ(ν) ≥ w bₖ(I) > 0 when t ≥ 1. This argument also covers k > n/2, where the displayed tuple formula would be unavailable.

The size can be quantified. Put Dₖ = bₖ(I), including D₀ = 1. For 1 ≤ k ≤ n/2, the trace identity implies

> Dₖ ≥ (n)ₖ − k(n)ₖ₋₁ = (n+1−2k)(n)ₖ₋₁.

Indeed, C(k,i) ≤ k C(k−1,i) for i < k. Sum against Dᵢ ≥ 0 to bound the terms below k. In particular **b_{t+1}(ν) > n−2t−1** whenever 2(t+1) ≤ n and t ≥ 1. More generally, for 3t ≤ n and t < k ≤ 41t/40 this walk has bₖ(ν) > (38/79)(n−t)_{k−t}, since 79(n+1−2k) > 38(n+1−k). Every admissible law has bₖ ≤ Tₖ ≤ 2(n−t)_{k−t} in this range, by extending fixed t-tuples. The example is within a factor 79/19 of this universal upper bound.

**A main-theorem instance.** Take n = 300,000,000 and t = 100,000,000. Since 16 < ln t ≤ ln n < 20, we have t ln t > 10⁶(ln n)² and 3t = n. The [actual choice of r](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Definitions.lean#L52-L64) includes at least two million levels above t. The first has b_{t+1} > 99,999,999. Both inputs can be μ. This is an exact construction specified by a probability law. No large permutation matrix needs to be stored.

## Why the large levels cost so little

Use the [actual doubling parameters](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L86-L111). Write L = ln n, u = t ln t / L, j = ⌊u/16⌋, ℓ = t+j, r = t+⌊u/40⌋ and a = ℓ−r. The [threshold inequalities](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Threshold.lean#L26-L47) give 1 ≤ L and 10⁶ L ≤ u ≤ t. Thus j ≤ t/16, r ≤ 41t/40, 2ℓ ≤ n, a ≥ j/2 and a ≥ 3u/80−1.

For two input laws, [Lemma 4.1(c)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L69-L82) bounds the output collision statistic by Tᵣ(ν²) for the symmetrization ν of one of the inputs. Here ν² means convolution. Write cₖ = bₖ(ν²) ≥ 0. The [entry-cost bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L72-L84) and [adding-entries estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L100-L107) give

> T_ℓ(ν²) ≤ 4 · entryCost(n,t) ≤ exp(u/153)/n.

**All high levels.** For t/4 < k ≤ r, [shortening the tuple](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/levels.tex#L48-L56) gives C(r,k)/C(ℓ,k) ≤ (r/ℓ)^k ≤ exp(−ka/ℓ) ≤ exp(−4a/17). Sum against the nonnegative C(ℓ,k)cₖ. The total high-level contribution is at most exp(u/153−4a/17−L) < 1/n²⁰⁰⁰.

**Only the levels k > t.** These are the ones with the missing denominator. For t < k ≤ r, write the same ratio in the reverse direction,

> C(r,k)/C(ℓ,k) = ∏_{i=0}^{a−1} (ℓ−k−i)/(ℓ−i).

Each denominator is at least r+1 ≥ 16j. The numerator factors have arithmetic mean ℓ−k−(a−1)/2 ≤ 3j/4. By the arithmetic-geometric mean inequality the ratio is at most (3/64)^a < exp(−3a), since e < 11/4 and (11/4)³ < 64/3. Summing gives at most exp(u/153−3a−L) < 1/n¹⁰⁰⁰⁰⁰. Terms with k > r have zero coefficient.

For both exponent comparisons, substitute a ≥ 3u/80−1. For c = 4/17 or 3, respectively,

> (ca + L − u/153)/L ≥ 1 + 10⁶(3c/80 − 1/153) − c > 2,000 or 100,000, respectively.

## A nearly sharp bound for the whole step

For 1 ≤ k ≤ t/4 set xₖ = C(t,k)bₖ(ν). These numbers are nonnegative and sum to at most 1. [Squaring the walk](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Levels.lean#L63-L70) gives cₖ ≤ bₖ(ν)². Set Rₖ = C(r,k)/C(t,k)². For k+1 ≤ t/4,

> Rₖ₊₁/Rₖ = (r−k)(k+1)/(t−k)² ≤ (41/40)(1/4)/(3/4)² = 41/90.

The low-level contribution is at most ∑ Rₖxₖ² ≤ R₁(∑xₖ)² ≤ r/t². This calculation uses only the trace sum and positivity. It bypasses the disputed intermediate lemma. Add the high-level estimate and the constant term to get 1 + r/t² + 1/n²⁰⁰⁰.

For a first example, let H be uniform on the subgroup fixing one specified point. For i < n, [orbit counting](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Subgroups.lean#L17-L41) gives Tᵢ(H) = i+1. The specified point is absent or in any one of the i positions. Put μ = (1−1/√t)U + H/√t. Since H² = H, symmetrizing μ gives weight 1/t on H, and symmetrizing μ² gives weight 1/t². Thus the input collision statistic at t is exactly 2 and the output for μ and μ at r is exactly **1 + r/t²**.

## The first two omitted levels can strictly increase the answer

Call the preceding point-stabilizer mixture μ₀. We can change it without changing a single transition probability on t-tuples. The change increases the doubled score by an explicit positive amount.

Choose a block of t+2 labels avoiding the point fixed by H. Let K be the group of permutations preserving this block as a set. Write χ(g) for the sign of g restricted to the block. Define the **signed** weight η(g) = χ(g)/|K| on K and zero elsewhere. Put

> δ = (1−1/√t)/C(n,t+2), μ = μ₀ + δη.

This is an ordinary probability law. A transposition inside the block pairs the positive and negative weights, and δ/|K| = (1−1/√t)/n! is exactly the uniform part of μ₀ at each permutation. Both μ and μ₀ are symmetric under inversion. The threshold gives t ≥ 2, so δ > 0.

The same transposition belongs to the subgroup defining H. Multiplying by it on either side pairs opposite signs, giving Hη = ηH = 0 under convolution. Also Uη = ηU = 0. Since χ is multiplicative, η² = η. Thus

> μ² = μ₀² + δ²η, μ⁴ = μ₀⁴ + δ⁴η.

On any tuple of at most t labels, at least two block labels are unseen. Composing on the right with their transposition leaves the starting tuple unchanged and reverses the sign. All signed transition probabilities therefore vanish on these tuples. The input score at t remains exactly 2.

To compute the change on longer tuples, extend Tᵢ linearly to signed weights. For 0 ≤ i ≤ r, each orbit of K on ordered i-tuples is determined by which positions use block labels. The contribution of an orbit to Tᵢ(η) is the average of χ on the subgroup fixing one tuple in that orbit. Indeed every tuple in the orbit has the same sum of signs over its stabilizer, and the orbit size times the stabilizer size is |K|. This average is zero if two block labels remain unseen and one otherwise. Thus exactly the patterns using t+1 or t+2 block labels contribute. Both counts fit the complement whenever they are nonzero because i ≤ r < n. Consequently

> Tᵢ(η) = C(i,t+1) + C(i,t+2) = C(i+1,t+2).

The [collision identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L33-L36) gives the output score for μ and μ as Tᵣ(μ⁴). It is exactly

> **1 + r/t² + δ⁴ C(r+1,t+2) > 1 + r/t².**

Here r ≥ t+2 because u ≥ 10⁶. The change is confined to exactly two levels. Apply the [trace identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Levels.lean#L42-L47) separately to μ⁴ and μ₀⁴ for i = 0 through r, where 2r ≤ n. Subtraction gives a triangular system with diagonal C(i,i) = 1. The displayed formula for Tᵢ(η) uniquely forces increases of δ⁴ at levels t+1 and t+2 and zero change at every other level through r. No positivity assumption on η is needed. The earlier bound on the entire omitted contribution still applies.

## Consequence for the diameter theorem

The [only direct use of the product bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L19-L32) assumes 4k ≤ t. For larger k the proof [switches to a different bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L55-L70). No invalid quotient is taken. The [iteration](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Third.lean#L27-L45) stops calling doubling when 3t > n. The [whole-group step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/WholeGroup.lean#L116-L132) then feeds the [diameter bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L76-L110), which uses a separate factorial estimate for bounded n. The rewritten argument improves the numerical collision bound at the same r. This alone does not change the diameter's asymptotic order.

## Checks

Run `python3 -B level_checks.py` and `lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Levels.lean`. The [Python check](level_checks.py) counts tableaux for n through 22, enumerates every permutation for n through 8, tests the ratios and checks the large example's inequalities using rational arithmetic. The [Lean check](Levels.lean) proves five arithmetic statements, including the exponent comparisons after scaling rational quantities. The real-valued argument, trace estimates and proof connections above are written mathematics. [Python output](level_checks.log) · [Lean output](Levels.log).

Run `python3 -B parity.py` for the [signed-block check](parity.py). On six labels with t = 2 it composes the full probability laws using exact arithmetic in √2. All 30 input rows agree, while the doubled score increases by δ⁴ at length three and 5δ⁴ at length four. On eight labels the check enumerates the subgroup, verifies its signed convolution and recovers the two changed levels by triangular inversion. These small cases test the algebra. The argument above applies at the theorem’s much larger threshold. [Output](parity.log).
