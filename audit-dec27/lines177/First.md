# Note 177 · When does the lower bound first exceed the clause count?

**The first crossing occurs at $w=133$.** The [estimate in the introduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/intro.tex#L24) is accurate. The actual Lean formula then contains 1,086,455,745,649,249,786,092,796,824,848,962,856,624 clauses, between $2^{129}$ and $2^{130}$. With absolute coefficients below $2^{8512/3}$, every two-premise semantic refutation needs **more than $2^{130}$ lines**.

The [upstream description](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/README.md#L54-L56) says this comparison was left out. The [general admissibility lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L54-L75) starts at $w=160$, so evaluating the displayed power alone would leave a gap. We check the hypotheses of [the lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/SmallCoefficients.lean#L77-L83) directly at 133.

## Counting clauses

Use the [standard parameters](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L138-L154) and [word length](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Circuit.lean#L87-L94). Put $A=(1+wn)Ln$, $S=(A+1)L$, $W=S+nL$ and $E=S+A$. The [inner vertices and weights](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Formula.lean#L29-L39) and [gate types](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Circuit.lean#L12-L26) give $W$ inputs, $S$ sums and $E$ extrema.

Each [word adder](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Formula.lean#L23-L44) contributes $14K+2$ clauses. Using [both copies](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Formula.lean#L75-L103), the exact list length is

$$W(2K-k-2)+S(28K+4)+E(60K+8)+30K+4.$$

The last term covers the two output adders and two constant words. The maxima and minima [keep a gate at the final choice](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Circuit.lean#L64-L73). Using one fewer gate per reduction would remove $(A+1)+(1+wn)L$ extrema. Either count strictly exceeds $2^{w-3}$ for each $2≤w≤132$, and both are strictly below it at 133. This is a comparison with the specific lower bound in [Proposition 5.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/formula.tex#L50-L58). It says nothing about when the actual shortest refutation first exceeds the clause count.

## Why the bound already applies

At $w=133$, $k=8512$, $n=8513$, $L=385501329920$ and $K=8522$. Set $N=1+(w+1)n$ as in the [game](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L23-L26). All integer conditions of admissibility hold. Since $4NL+4≤2^{112}$, its natural logarithm is at most $112\log 2<112$. We check $22nw^2·112≤L$.

The [variable count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Formula/Size.lean#L64-L68), including unused bits, is $v=12(W+S+E+1)(K+1)$. Set $B=2^{2838}$. The coefficient restriction implies absolute values at most $B$. The check gives

$$(vB+1)w(4N+2)^w≤2^k,$$

so $vB+1≤R$. These are all the conditions needed for the semantic line bound. [Ordinary steps](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Main.lean#L42-L54) satisfy the semantic rule as well.

## Reproduction and scope

Run `sh first.sh` here with Lean 4.34.1 and Std. [First.lean](First.lean) checks the complete finite comparison before the crossing, both counts at the crossing, and the integer inequalities sufficient for admissibility and the row bound. The [runner](first.sh) verifies [four axiom reports](first.log). Identifying the counts from the circuit, bounding the logarithm and applying the upstream theorem are written steps. This test does not construct the enormous formula.
