# Note 216 · The bias, the cutoff and the order of the graph

**The positive drift is real for the published rule. Theorem 1.1 survives.** Two independent checks show why. Keeping the rule unchanged, a variance estimate proves the [same bisection bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/intro.tex#L12-L14) already at $N\ge 2^{262416}$ vertices using the two certified edge probabilities. Proposition 7.1 alone gives $N\ge 2^{262418}$ with the same estimate. There is a unique central threshold in $(-0.0319,0)$ giving equal color probabilities. At the paper’s $N\ge 2^{525000}$ it restores the [Section 3 scale](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/trade.tex#L51-L54) for the number of moves, with the same radius and number of rounds.

## Which coloring drifts?

The [Drift review](../../v1-audit/216/Drift.md) uses the [actual witness](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Main.lean#L16-L23). The [certificate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run/Numbers.lean#L13-L27) indexes red by `true`. Its [last step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run.lean#L52-L77) turns round 240 into colors after 241 rounds, with the [grid factor](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Grid.lean#L21-L22) squared. Then the [one-sided truncation estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Truncation.lean#L102-L113) subtracts at most $10^{-12}$ per event. In particular the lower drift estimate uses $(5000008/10^7)(1-2/10^9)^2-10^{-12}-2^{-24}-1/2>0.73\cdot10^{-6}$, with $2^{-24}$ allowed for the fluctuation. Even the rounded red lower bound $0.5000007-10^{-12}$ is strictly above half. The [transfer](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L23-L30) preserves this marginal for every vertex.

The probability statement applies separately to each graph and each fixed transfer satisfying those conditions. It describes typical outcomes. The [main theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L9-L19) asks only for one bisection. [Proposition 7.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L72-L78) bounds absolute bias and leaves its sign open. Simply exchanging red and blue preserves its guarantees.

## A smaller sufficient order for the unchanged rule

Let $R=2^{18}+241$ and $B=3\cdot2^R$. Each independent input can influence at most [B vertex colors](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Balance.lean#L27-L33). For any finite sum $S=\sum_j S_j$ of bounded functions of finitely many independent inputs, with each input read by at most $b$ summands,

$$
\operatorname{Var} S\le b\sum_j\operatorname{Var} S_j.
$$

Reveal the inputs in fixed order. Let $D_i S_j$ be the change in conditional expectation on revealing input $i$. It vanishes for summands that ignore this input, by independence. Apply Cauchy to the at most $b$ remaining terms in $D_i S$, take expectations and sum over $i$. Distinct reveal increments are orthogonal because the later one has conditional mean zero. This gives the displayed inequality for the sum and its summands.

For the red count $X$ this gives $\operatorname{Var}X\le BN/4$. Its expected absolute deviation from its own mean is at most $\sqrt{BN}/2$. For $N\ge2^{R+33}$ this is below $9.5\cdot10^{-6}N$, and $2<0.5\cdot10^{-6}N$. The [original rebalancing proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L44-L61) now costs at most

$$
(1.5\cdot0.08012+0.00001)N+\sqrt{BN}/2+2 < 0.1202N.
$$

This improvement uses only Proposition 7.1 and the transfer. It retains the linear bias charge.

**Using the two edge events together.** Let $a,b$ be the actual probabilities of both endpoints red and both blue on the tree. Equal endpoint marginals imply that the bias is $|a-b|/2$, as in the [previous rebalancing check](../../v1-audit/216/Balance.md). With the one-edge charge for the prescribed rebalancing procedure, the leading term per vertex becomes
$$
\tfrac32(1-a-b)+\tfrac12|a-b|
=\tfrac32-a-b-\min(a,b)\le0.120181000003.
$$
Here the [two rounded probabilities](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run.lean#L73-L77) and [their use after truncation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule.lean#L44-L57) give $a\ge0.4599418-10^{-12}$ and $b\ge0.4599386-10^{-12}$. For $N\ge2^{R+31}=2^{262416}$ the fluctuation per vertex is at most $\sqrt{3/2^{31}}/2<0.0000188$, and $2/N<0.0000001$. The sum remains strictly below $0.1202$. The expectation bound supplies at least one successful outcome. This argument does not require an exactly balanced tree rule.

## A unique unbiased threshold at the same radius

Replace only the [central label cutoff](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Definition.lean#L36-L55) by $t\in[-0.0319,0]$, keeping [ties blue](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L37-L44). The [locality proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Local.lean#L119-L145) still applies. Couple all cutoffs by using the same Gaussian inputs. As $t$ increases only unpinned red labels can turn blue. Messages are monotone under that change and red vertices can only disappear. The red probability $p(t)$ is continuous since only finitely many labels affect a color and their fields have no atoms.

At zero, negating all inputs almost surely exchanges labels and negates all messages. Both versions cannot be red because the three votes negate. Both can be blue. At an unpinned red root with incoming messages $(-1,0,0)$ all votes tie. A zero message comes from an unpinned red vertex with pinned children of opposite signs. An unpinned blue vertex with two such zero inputs gives $-1$. These patterns stabilize by round three. They have positive probability since, conditional on arc variables, independent vertex Gaussians give every prescribed finite collection of nonempty open field intervals positive probability. Thus $p(0)<1/2$.

With three zero inputs the unpinned root follows its label. Force those messages with the same branches, using positive fields for their unpinned red vertices, and put the root field strictly between any two cutoffs. This proves strict decrease. Since $p(-0.0319)>1/2$, a unique interior cutoff gives $p=1/2$.

Both-blue edges persist under this change. At half marginals, both-red and both-blue have equal probability, so the new tree cut probability is at most

$$
1-2(0.4599386-10^{-12})=0.080122800002.
$$

This suffices for [Theorem 1.1 with $k=16$ in the transfer estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L104-L121). It does not certify the tighter $0.08012$ of Proposition 7.1 for the modified rule.

For the transferred cut count $K$, each input affects at most $3B$ edge indicators among $3N/2$ edges, so $\operatorname{Var}K\le9BN/8$. By Chebyshev and a union bound, both $X$ and $K$ lie within $H=2^R\sqrt N$ of their means except with probability at most $(33/8)2^{-R}$. Here $\mathbb E X=N/2$. For $N\ge2^{525000}$, $H\le2^{-115}N$. Moving any requisite vertices from the larger side leaves at most $\mathbb E K+4H<0.1202N$ cut edges.

## Replay and limits

Run `sh replay.sh` with Lean 4.34.1 and Python 3. The [runner](replay.sh) verifies the digest of [Messages.lean](Messages.lean), an unchanged copy of [the original](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Messages.lean#L1-L41) under [CC0](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/LICENSE-CC0). [Cutoff.lean](Cutoff.lean) checks the updates for arbitrary integer messages, induction on arbitrary two-predecessor arc systems, the two local witnesses, the finite Cauchy estimate for integer increments and the numerical margins. See [thirteen axiom reports](expected.log). Clearing denominators gives the rational Cauchy and edge inequalities. Continuity extends them to the real inputs, or one can use the displayed identity directly for the edge calculation. The graph and probability arguments, the correspondence of the arc recursion and the existence of the cutoff are written proofs. This gives no numerical cutoff and does not rebuild the upstream probability or certificate computations.
