# Note 216 · Does the weaker truncation certificate change the cut bound?

**Finding 15 does not change Theorem 1.1.** The [formal proof's allowance](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/README.md#L48-L50) is $10^{-12}$, while the [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L150-L154) gives an error below $2^{-160}$ for the edge colors. These estimates cover different neighborhoods. Using the formal proof's own estimate for one label, the stronger error bound follows at **both** places where the truncation lemma is used.

## How far does a change propagate?

The [generic lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Truncation.lean#L81-L113) pays for a possible change anywhere within 300 steps. Each [color after 241 rounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Local.lean#L133-L142) uses only labels within 241 steps. This gives the following smaller radii.

| Event | Radius in colors | Sufficient radius in labels |
| --- | ---: | ---: |
| [An endpoint or both ends of one edge](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule.lean#L44-L57) | 1 | 242 |
| [A specified cluster is free and has a specified color](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Clusters/Probability.lean#L38-L57) | 6 | 247 |

Run the full and truncated rules with the same Gaussian variables. On agreement of all labels in the indicated ball, the relevant colors agree. Thus the absolute difference in probability of **any** such event is at most the probability that some label changes in that ball. This works simultaneously for the two ends of an edge. It requires no independence among the label changes.

The [selection radius](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L80-L85) of $2^{18}+250$ in the appendix includes later decisions. It is not a third call on a ball of 250 labels. The [main proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Main.lean#L16-L27) uses the first row only.

## Recovering the paper's error bound

Put $n=2^{18}$ and $q=1-\tau^2=4087/4096$ using [the source parameters](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Definition.lean#L16-L23). The [single-label lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Truncation.lean#L47-L78) bounds the change probability by $36\varepsilon$ whenever $\varepsilon\ge0$ and $q^n\le\varepsilon^2$. In particular it is possible to use $\varepsilon=2^{-415}$. The required inequality is the exact integer comparison

$$
4087^{262144}\,2^{830}<4096^{262144}.
$$

This also implies $3q^n<2^{-828}$, the variance estimate used in the paper. A [ball of radius $r$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Background/Balls.lean#L90-L98) contains $3\cdot2^r-2$ vertices. The union bound through radius 247 is therefore at most

$$
36(3\cdot2^{247}-2)\,2^{-415}<2^{-160}.
$$

Taking the exact $\varepsilon=q^{131072}$ recovers even the paper's intermediate single-label estimate. Indeed $9q^n 2^{828}<1$, so $36\varepsilon<12\cdot2^{-414}$. The rounded value $2^{-415}$ alone would not give this last comparison.

With the exact $\varepsilon$, the test $36(3\cdot2^r-2)\varepsilon<2^{-160}$ holds through radius 249 and fails at 250. We checked the two neighboring integers by squaring the inequality. The left side increases with radius. These are limits of this union bound. The true probabilities at radii 250 and 300 could be smaller.

## Would the looser number have been enough?

Yes. Take the [four lower bounds Lean uses](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run.lean#L67-L77), keeping the losses for red and blue separate as in the proof. If each event loses at most $d$, then the edge cut probability is at most $0.0801196+2d$ and the bias at most $0.0000024+d$. The [two limits in Proposition 7.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L70-L78) both hold for $d\le 2\cdot10^{-7}$. That is 200,000 times the allowance actually used.

At those proposition limits, the [transfer step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L108-L131) still leaves $971/409600000$ below the [theorem's target of 0.1202 edges per vertex](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L8-L19). This calculation uses the stated size threshold $N\ge2^{525000}$. It does not need the paper's stronger intermediate event probabilities. The [earlier review of finding 58](../../findings-56-58/Endpoints.md) addresses those probabilities and the alternative argument using just the two same-color events. The [joint-selection issue in finding 41](../../theorem-examples/README.md#note-216--equal-individual-probabilities-can-hide-different-joint-behavior) concerns the separate appendix construction.

## Reproduction and limits

[The Lean file](Tail.lean) checks the integer inequalities with the kernel and imports only Init. [The Python check](budget.py) also verifies the loss allowance and final margin using rational arithmetic. Compare with [the axiom report](Tail.log) and [the arithmetic log](budget.log).

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 Tail.lean | diff -u Tail.log -
python3 -B budget.py | diff -u budget.log -
~~~

The event comparison above is a written deduction from the upstream lemmas. We did not rebuild the probability development or rerun the computation producing the four original lower bounds.
