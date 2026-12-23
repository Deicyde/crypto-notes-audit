# Finding 59 · A good round where the growth factors differ exponentially

**The change in Definition 5.5 can weaken the bound in a round that the proof actually counts as good.** In a ten-variable example it lowers the guaranteed fraction of nonzero inputs by **37.5%**. In a family of examples the ratio of the two guarantees exceeds 2^κ / 3. Both tests still imply the stated OR lower bound.

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L65-L79) puts a degree limit on each derivative in a union. [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Unions.lean#L67-L77) accepts the union whenever *some* low-degree polynomial is nonzero on exactly that set. The growth factor Xᵦ measures how much the largest admissible expansion increases a set when the variables lost at step b can be changed freely. A larger factor means a weaker guarantee in [Lemma 5.7](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L97-L120).

## A minimum-degree example

Take κ ≥ 2, m = 70 and round j = 1. Use one variable x and three disjoint groups of κ, κ−1 and 2κ+2 variables. Let Y, Z and R be the products within those groups. Let H be the product of (1−yᵢ) over the first group. Thus H is 1 when every yᵢ is zero. Define

> Q = H + xZ(1+Y) + ZR.

This has 4κ+2 variables, Q(0) = 1 and degree 3κ+1 ≤ 70κ/20, as [Theorem 5.1 requires](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L9-L16). Every polynomial with the same nonzero set needs degree at least 3κ+1. Set x = 0 and all yᵢ = 1. The restriction is nonzero only at the all-ones input on the remaining 3κ+1 variables. Its [unique multilinear polynomial](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/facts.tex#L5-L10) must be a nonzero multiple of ZR.

Give x lifetime 3, every yᵢ lifetime 2 and all other variables lifetime 1. All these draws lie below the cap, so finding 60 plays no role. In [the score calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L20-L37) the monomial xZY has 2κ variables and durability min(κ+1, 1+κ, 2κ) = κ+1. Its score is 3κ+1, tied with ZR. Every other monomial scores at most 2κ. The winner xZY satisfies κ+1 > 2κ−κ, so [the round is good](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Score.lean#L73-L83).

## Which union changes the estimate?

At b = 1 the y variables are lost. Only x survives longer. The [candidate sets](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L42-L51) can therefore be ∅ or {x}. Their largest possible guesses D are κ and κ+1 respectively.

| Guess in the window | Derivatives | Union of nonzero sets | Paper | Lean |
|---|---|---|---|---|
| D = κ+1 | ∂ₓQ = Z(1+Y) | Z = 1 | Accept | Accept |
| D ≤ κ | Q and ∂ₓQ | H = 1 or Z = 1 | Reject | Accept |

The first union is unchanged when the y variables are freed. The second contains the degree-(3κ+1) derivative Q, which exceeds the limit 3κ. Its union is precisely the nonzero set of H+Z, of degree κ. Freeing the y variables expands that union to the entire cube. With q = 2^κ, its original fraction is 1/q + 2/q − 2/q². Hence

> X₁ in the paper = 1. In Lean, X₁ = q²/(3q−2) > q/3.

At b = 2 only the empty derivative remains. Both tests accept Q at the higher limit 6κ. No variables are lost at later steps. Consequently the entire product in Lemma 5.7 differs by the same factor.

| κ | Inputs checked | Paper X₁ | Lean X₁ | Paper guarantee | Lean guarantee | Observed fraction |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1,024 | 1 | 8/5 | 451/1,280 | 451/2,048 | 451/1,024 |
| 3 | 16,384 | 1 | 32/11 | 3,847/22,528 | 3,847/65,536 | 3,847/16,384 |
| 4 | 262,144 | 1 | 128/23 | 31,759/376,832 | 31,759/2,097,152 | 31,759/262,144 |

The choice of polynomial matters even at minimum degree. Replacing Q by Q+xH preserves the nonzero set, degree and winning score. Now the derivative in x alone has support H = 1 or Z = 1. Both tests give the larger factor. [Lean's Theorem 5.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds.lean#L48-L56) starts with a support and can choose a representative.

## Why the main theorem survives

1. **The direction is fixed.** For identical lifetimes every union accepted by the paper is accepted by Lean. A [finite union of low-degree supports](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Facts.lean#L141-L165) is itself a low-degree support. Shifting each D to max(0,D−κb) preserves the same union and the window condition, since D* ≥ κb and [durability is nonnegative](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Unions.lean#L10-L12). Repeated guesses do not change a maximum. Hence the Lean loss is always at least as large. The difference in **expected** total loss for this Q is strictly positive under the same capped lifetime law, even with j fixed at 1. The displayed draw alone has [probability](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Lifetimes.lean#L21-L32) θ^(5κ+4)(1−θ)^(4κ+2), where θ = 2⁻²⁴. The event is extremely rare.
2. **The winning guess passes the stricter test.** Write D for the winning durability in any good round. For any candidate W and any monomial S′ containing W, both |W| and the durability of S′ are at least max(0,D−κb). The score of S′ is below 2D+κ. Subtracting gives |S′|−|W| ≤ 2κb+κ−1 ≤ 3κb for b ≥ 1. [Lean proves this bound for the individual derivatives](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/GoodRound.lean#L18-L47) before combining them. Thus either definition suffices for the [chain of inequalities](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/GoodRound.lean#L49-L75).
3. **The average already covers the larger loss.** The [expectation bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Loss.lean#L89-L119) uses just nonempty low-degree supports and [at most 2κb distinct unions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Unions.lean#L83-L92). It bounds the expected sum of logarithms by 0.34κ with the broader test. The [averaging argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds.lean#L57-L77) therefore retains the lower bound 1.8/3^κ.

The distinction matters for what this witness establishes. The [many-scale argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L57-L65) seeks a support of probability at most 1.5ε + ε/4 with ε ≤ 3^(−κ). Our example already has probability at least (1−2⁻²⁵)^κ because H = 1 suffices at every scale. This exceeds 1.75/3^κ. Even padding the example with unused variables cannot make it the rare support required by that argument. [Theorem 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L110-L131) keeps the same constant 1/3300, and the [one-scale case](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L67-L76) bypasses this test altogether.

The [shorter proof](Prefix.md) gives a separate way to avoid both disputed steps while preserving the main constant.

## Reproduction

[good_round.py](good_round.py) enumerates the three cubes, reconstructs their multilinear coefficients, checks the score, both growth factors, support certificates and the alternative representative. [Support.lean](Support.lean) proves five integer statements about the window, the winning guess, the parameters and the lower bound on the ratio. The general family and proof trace above are written arguments. These standalone checks do not rebuild the upstream project.

```sh
python3 -B good_round.py
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Support.lean
```

[Python output](good_round.log) · [Lean output](Support.log)
