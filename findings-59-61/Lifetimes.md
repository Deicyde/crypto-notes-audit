# Finding 60 · How many rounds can the lifetime cap change?

**The cap can turn a good round into a bad one, never the reverse. At most 2/31 of the rounds can change, and that fraction is attainable.** Even the probability of changing the very last round can exceed 99.99998% at parameters selected by both main proofs. Theorem 5.1 and the final OR degree bound survive because Lean counts good rounds directly in the capped experiment.

## A sharp bound, including ties

Couple the two experiments by starting with the same lifetimes and replacing each λ by min(λ,m) for Lean. In round j ≤ m the [surviving monomials](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Score.lean#L87-L92) are identical. Set h = m−j and t = κh. A monomial of size a and [durability r](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L20-L30) scores a+r. A round is good if **some** highest-scoring monomial satisfies a < r+κ.

The cap changes r to **min(r,t)**. Indeed, write u = c−1 in the printed formula. The cost at u is the number of variables still alive after u+1 more rounds, plus κu. For u < h the cost is unchanged. From u = h onwards every capped cost is κu, with minimum t. All uncapped costs in that range were at least t.

**Direction.** Suppose a capped winner of size a is good. Then a < min(r,t)+κ and it still qualifies before capping. Any original bad winner of size b and durability s has b ≥ s+κ. If s > t then b > t+κ > a, so its capped score b+t would beat the chosen winner. If s ≤ t its score stays unchanged, so the chosen good monomial must at least tie it before capping. Either way the uncapped round was good.

**Location.** Let the maximum degree be d = qκ+u, with 0 ≤ u < κ. A flip requires d ≥ κ, since otherwise all monomials qualify. It also requires t < d, since durability is at most the size. Thus only the last q rounds and possibly the one just before them can change.

For that extra round h = q, we have d < t+κ. An uncapped good winner must lose durability, or it would still be a good winner. Its size is therefore at least t+1. After capping it still qualifies and scores at least 2t+1. A bad winner must beat it strictly. A bad monomial of size b scores at most 2b−κ. Hence 2d−κ ≥ 2t+2, or **2u ≥ κ+2**. Necessarily q ≥ 1.

Under [20d ≤ κm](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L9-L16), the usual q rounds are at most m/20. In the extra case m ≥ 20q+11, so the fraction is at most (q+1)/(20q+11) ≤ **2/31**.

### Examples attaining the bound

Take the constant 1 plus monomials on disjoint sets of variables. Call lifetime m+q+1 long. A single size-d monomial with all lifetimes long changes exactly the last q rounds. When the extra round is possible, take a size-(t+1) monomial with all lifetimes long and a size-d monomial with t+2−u long variables, the others having lifetime m−q. At round m−q the two tie at 2t+2 before capping. The first qualifies. The second is bad and wins alone after the cap. It disappears in the next round, leaving the first to flip the last q rounds.

For κ = 20, d = m = 31 the monomials have sizes 21 and 31. The first has 21 long lifetimes. The second has 11 long lifetimes and 20 equal to 30. All these assignments have positive probability.

| Round | Original best score | Capped best score | Classification |
|---|---:|---:|---|
| 1–29 | Unchanged | Unchanged | Same |
| 30 | 42 | 42 | Good → bad |
| 31 | 42 | 21 | Good → bad |

In round 30 the *best score itself* conceals the change. The cap breaks a tie in favor of the bad monomial.

## Do the main proofs actually choose these parameters?

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/or.tex#L16-L26) and [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L110-L131) can choose different m. Write ℓ = log₂(1/ε) and θ = 2⁻²⁴. In the many-round case each takes the largest integer m for which nθᵐ reaches its respective cutoff. The paper uses 2(ℓ+2) ln 2 and Lean uses 4ℓ. Since ℓ ≥ log₂ 3 > 1.5, the second cutoff is between one and three times the first. One round changes nθᵐ by a factor of 2²⁴. Thus Lean can take one fewer round.

At n = 2⁵⁰⁸ we have nθ²¹ = 16. The examples use κ = ⌊log₃(1/ε)⌋, the [choice proved available in Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L84-L92).

| Error ε | κ | Paper m | Lean m |
|---|---:|---:|---:|
| 1/4 | 1 | 21 | 21 |
| 1/32 | 3 | 21 | 20 |
| 1/1024 | 6 | 20 | 20 |

The earlier example with κ = 1, m = 20 and n = 2⁵⁰⁸ is valid for Theorem 5.1. For κ = 1 under this parameter rule, ℓ < log₂ 9 < 4, so both cutoffs are below 16. Both main proofs would choose m = 21 instead. To exhibit the original probability at a **shared main-proof choice**, use the last row.

### A forced polynomial at the shared choice

Take P = 1 − e₁ + e₂ − e₃ + e₄ − e₅ + e₆, where eᵢ sums all square-free monomials of size i. On an input with w ≥ 1 ones its value is the binomial coefficient C(w−1,6). It vanishes exactly at weights 1 through 6. The degree equals κm/20 = 6. Every multilinear representative of this support of degree at most six has the same coefficients after normalizing its constant to 1. Indeed the zero on each set of size i ≤ 6 determines that set's coefficient from all smaller ones.

If at least six variables live to 20 and at least one lives to 21, a size-six monomial has positive uncapped durability. The original best score is at least seven, so every winner qualifies. After capping the best score is six and all winners fail. Conversely, fewer than six survivors make every monomial qualify, and without a round-21 survivor all durabilities already vanish.

Reserve five disjoint groups of 2⁴⁹⁶ variables. Ask for a round-20 survivor in each and one round-21 survivor from the rest. The expected counts are 2¹⁶ in each group and 4091/256 in the remainder. Independence within each group and a union bound give failure probability at most

> 5 exp(−2¹⁶) + exp(−4091/256) < 2·10⁻⁷.

This is a probability for a **fixed last round**. The chance of a changed flag in a uniformly sampled round is at most 1/20 here.

## Why neither theorem loses anything

1. [Lemma 5.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Score.lean#L95-L132) bounds the number of bad rounds for every assignment of lifetimes. Applied directly to the capped draws, [at least 90% are good](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds.lean#L32-L46). No deduction for changed flags is necessary.
2. [Theorem 5.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds.lean#L48-L77) uses that same capped sample to bound the expected loss and the support in good rounds. For a fixed j the [probability of each bit being one](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Lifetimes.lean#L92-L102) is still θʲ/2, independently. The resulting support probability is the paper's quantity and the lower bound remains 1.8/3^κ.
3. The [main contradiction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L57-L65) needs a support with probability at most 1.75ε, less than 1.8/3^κ. The example above cannot be that support. Split the variables into eight equal groups. In every observed round, each group has expected weight at least 2²⁴ under the biased input distribution. If the first seven groups each contain a one then P is nonzero. Thus its support has probability at least 1−7 exp(−2²⁴) > 0.999999, while 1.75ε < 0.002.
4. Lean [checks the origin bound for its own m](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L94-L108) and [uses ℓ ≤ 3.2κ and log₂(2n/ℓ) ≤ 51m](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L121-L131). The product 3.2 · 51 · 20 = 3264 fits the stated constant 3300.

The [shorter proof](Prefix.md) gives a separate way to avoid both disputed steps while preserving the main constant.

## Reproduction

Run `python3 -B cap_window.py` and `lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Cap.lean` from this directory.

[Lean proof](Cap.lean) · [Axiom report](Cap.log) · [Python check](cap_window.py) · [Expected output](cap_window.log)

Lean checks the minimum formula, the two-winner comparison, the possible rounds and the fraction bound as standalone arithmetic statements. Python checks 630 sharp constructions, the parameter choices, all 28 clipped survivor-count cases for the degree-six example, and rational bounds on the probabilities. The proof for arbitrary polynomial supports, the correspondence to the source and the probability arguments above are mathematical deductions. No simulation of 2⁵⁰⁸ variables or upstream Mathlib build is required.
