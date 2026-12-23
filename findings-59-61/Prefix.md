# Findings 59 and 60 · How much of the OR proof is necessary?

**The first half of the tested scales suffices for the main lower bound.** This argument uses the paper's stricter degree test and reads only lifetimes through Lean's original cutoff. It never has to score a round where the cap can affect the result. For small numbers of scales the uniform-input estimate alone suffices.

This is a separate mathematical argument based on [Note 209](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Statements.lean#L66-L84). The stages below distinguish a scale being tested from the later observations used to score it. We can stop testing scales early because we still observe some later rounds.

## A finite stopping rule for Theorem 5.1

Let r ≥ 1 be the number of tested scales. Suppose the real multilinear polynomial P is nonzero at the origin, its degree is at most d, κ ≥ 1 and 20d ≤ κr. Put s = max(1, ⌈d/κ⌉). Sample lifetimes with survival probability θ = 2⁻²⁴ per round. Keep observations through **r+2s**. Fix a tested round j ≤ r and let Q be the restriction of P to the surviving variables Tⱼ. Write U_c = T_{j+c}. Let μ denote the uniform fraction of the Boolean cube in a set.

1. **Scoring needs at most s more observations.** In the [durability formula](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L18-L30), the term at c = 1 is at most d. At c > s the time charge κ(c−1) is already at least d. Thus the minimum, the best score and all qualifying ties are determined. The [deterministic good-round count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L32-L38) gives at least 0.9r good rounds for every draw.
2. **Use the paper's degree test through b = s−1.** For 1 ≤ b < s, consider the [candidate unions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L43-L54) B_b(D). Only derivatives in sets W of size at most d can be nonzero. At c = b+1 the candidate inequality forces D ≤ d+κb for any nonempty union. For c > 2s the time charge alone is at least 2κs ≥ d+κb. Thus observations through j+2s determine every nonempty union, the highest possible guess and the [individual derivative tests](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L66-L79). Zero derivatives cannot invalidate a degree test. The same reasoning applies to B₀ at the winning guess.
3. **Stop with a single expansion.** Let A be the set where Q is nonzero. Write A^U for the set of inputs that can be changed into a point of A by editing only coordinates in U. For every guess D,

   > B_{s−1}(D) ⊆ A^{U_s}.

   Indeed every derivative in this union differentiates in a subset W of U_s. Its value is an alternating sum of Q evaluated at points differing only in W. A nonzero sum has a nonzero term. This inclusion needs no information about later rounds.

For a good round let D be the winning durability. The [individual degree argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L101-L122) shows that every retained step accepts D. The [initial support and successive inclusions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/GoodRound.lean#L49-L75) give

> 2^(1−κ) ≤ μ(B₀(D)) ≤ μ(A^{U_s}) · ∏_{1≤b<s} X_b.

Here X_b is the largest expansion factor allowed by the paper at step b. Hence μ(A) ≥ 2^(1−κ) exp(−Y), with Y equal to the sum of the retained log factors plus log(μ(A^{U_s})/μ(A)). When s = 1 there are no retained factors. The final expansion alone suffices.

## Why the replacement costs little

Condition on Tⱼ, which fixes Q. Each coordinate in Tⱼ belongs to U_s independently with probability θ^s. By [growth of supports](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Growth.lean#L21-L32) and concavity of log, the expected terminal log factor is at most

> 3d · θ^(s/3) = 3d / 256^s ≤ 3κs / 256^s.

This fits inside the first term of the original allowance at index s. For b < s, the [paper's calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L81-L92) gives an expected cost at most κ(9b/256^b + 4.25b/16^b), rounding √18 up. It conditions on the future sets before exposing the variables lost at step b. The list of eligible sets is fixed before those lost variables are exposed. The expansion factors themselves depend on which variables are lost. Adding the bounds requires no independence between the successive costs. Extending both positive series to infinity gives

> E Y ≤ κ · (9·256/255² + 4.25·16/15²) = κ · 21956/65025 < 0.34κ.

For a uniformly chosen tested round, the probability of a good round is at least 0.9. Since Y ≥ 0, its conditional mean there is at most 0.34κ/0.9. The [same averaging step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds.lean#L49-L79) gives a support probability at least 0.9 · 2^(1−κ) · exp(−0.34κ/0.9) ≥ **1.8/3^κ**. The last inequality uses ln(3/2) ≥ 77/192 > 17/45, by the first four terms of its alternating series. At each j the [bit probability](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Lifetimes.lean#L92-L103) is θʲ/2. Thus this proves the same result for the uniform mixture of the first r scales. Taking r equal to all desired scales and observing 2s additional rounds also gives a finite proof for arbitrary r.

## Keeping the original cap and the main constant

Let ℓ = log₂(1/ε), L = log₂(2n/ℓ) and m = max(0, ⌊(L−3)/24⌋), as in [Lean's main argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L111-L136). Let d be the probabilistic degree. Throughout the theorem's error range ℓ ≥ log₂ 3. We have L < 24m+27.

- **m < 16.** The [uniform-input estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L68-L76) gives d ≥ ℓ−log₂(5/2) ≥ ℓ/7, since (5/2)⁷ < 3⁶. Now L < 387 and 7·387 < 3300.
- **m ≥ 16.** Take r = ⌈m/2⌉ and [κ = ⌊log₃(1/ε)⌋](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L84-L93). Then ℓ ≤ 3.2κ. Suppose 20d ≤ κr. With s as above we have 20s ≤ r+20 and r+2s ≤ m. The entire preceding argument fits under the original cap. For each tested round both lifetime experiments see the same observations through j+2s.

Crucially, [choose the small support anew](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L20-L43) using the mixture of the first **r** scales. The [origin estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L45-L55) only improves as the number of scales decreases, since θʳ ≥ θᵐ. The [choice of m](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L95-L109) bounds its probability by ε/4. The support therefore has probability at most 1.75ε, contradicting the lower bound 1.8/3^κ ≥ 1.8ε. Consequently

> d > κr/20 ≥ ℓr/64 ≥ ℓL/3300,

where the last inequality follows from 64(24m+27) ≤ 3300⌈m/2⌉ for m ≥ 16. Both cases give the published constant. This does not assert that one can drop half the terms from a fixed average while keeping its lower bound.

## Checks and limits

[Prefix.lean](Prefix.lean) proves five integer implications covering the observation window, rounding, scale count and cost comparisons. [Lean log](Prefix.log).

[prefix_cases.py](prefix_cases.py) checks all 2,187 three-variable multilinear polynomials with constant 1 and each other coefficient in {−1,0,1}. For κ = 1, 2, 3 it uses d = 3 and enumerates all remaining lifetimes from zero to one beyond the proposed cap, including ties. It checks 1,732,104 polynomial and lifetime combinations. The good cases check the winning guesses, the derivative tests, the successive inclusions, the final expansion and the resulting inequality. [Python log](prefix_cases.log).

The general probability argument and its application to the main theorem are written proofs. The finite checks do not replace those arguments.
