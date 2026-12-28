# Note 216 · How far is the actual coloring from a bisection?

**A linear number of vertices must change color, with overwhelming probability.** On every cubic multigraph of the [stated order][main], the transferred Section 7 rule has the following two properties simultaneously, except with probability at most $4\exp(-2^{174})$.

* The red side exceeds half by **between 0.73 and 2.37 vertices per million**. No bisection is closer than that excess.
* **Every** bisection obtained by changing at most 6.9 vertices per million cuts fewer than $0.1202N$ edges. Such bisections exist. Just change any set of red vertices of the required size.

For a concrete connected simple family take two cycles of length $N/2$ joined by the matching between corresponding vertices. The first conclusion rules out applying [Section 3's estimate][trade] of $2^R\sqrt N$ moves to the final rule. At $R=2^{18}+241$ and $N\ge2^{525000}$, this estimate is at most $2^{-115}N$, too small by a factor exceeding $2^{94}$ on the event above.

**Theorem 1.1 survives.** Section 3 follows a discussion of [unbiased rules][start]. The final rule has a small, strictly positive red bias. [Theorem 6.4][bias] and [Lean][formal] both charge for the bias explicitly. The calculation below also checks the conclusion on typical outcomes, independently of the [rebalancing argument](Balance.md).

## Reconstruct the marginals

For each [integer certificate][numbers] put

$$
L(n)=(1-2/10^9)^2 n/10^7-10^{-12}.
$$

This uses the [grid discount][grid] twice, as in the [last step][scale], and the [truncation loss][loss] once per event, at the [actual call][call]. Set

$$
r=L(5000008),\quad b=L(4999977),\quad a=L(4599419),\quad d=L(4599387).
$$

These bound red, blue, both red and both blue from below on the tree. By [transfer][transfer] the number $X$ of red vertices and the number $K$ of cut edges on the graph satisfy

$$
rN\le\mathbb E X\le(1-b)N,\qquad
\mathbb E K\le\tfrac32(1-a-d)N.
$$

This counts all $3N/2$ edges with multiplicities. Loops never cross. It uses no independence between neighboring colors.

## Why both estimates hold at once

Changing one independent input can affect colors only within [one ball][ball] of size at most $3\cdot2^R$. It can therefore change $X$ by at most $3\cdot2^R$ and $K$ by at most $9\cdot2^R$.

Reveal the inputs one at a time. For either count the changes in conditional expectation have conditional mean zero and absolute value at most $C=c\,2^R$, with $c=3$ or $9$. This follows by keeping the remaining inputs identical when comparing two values of the next input. Convexity on $[-C,C]$ bounds the conditional exponential moment at $\lambda$ by $\cosh(\lambda C)\le\exp(\lambda^2 C^2/2)$. Iterating and using Markov's inequality at $\lambda=s/C^2$ in both directions bounds the probability of a deviation above $sN$ by

$$
2\exp\left(-\frac{s^2 N}{2c^2 4^R}\right).
$$

With $s=2^{-24}$ the quantity $s^2 N/(2c^2 4^R)$ exceeds $2^{174}$ even for $c=9$, since $N/4^R\ge2^{230}$. Take the union bound. On the remaining event,

$$
0.73\cdot10^{-6}<r-s-1/2\le X/N-1/2\le1/2-b+s<2.37\cdot10^{-6}.
$$

A change of color affects at most three edges. The number of cut edges per vertex after any allowed changes is at most

$$
\tfrac32(1-a-d)+s+3(6.9\cdot10^{-6})<0.120199866.
$$

## Reproduction

[Python](drift.py) checks the rational margins. [Lean](Drift.lean) checks the integer scaling and the implications for all positive orders given the count inequalities. The probability argument is by hand. We took the upstream certificate inequalities and transfer as inputs and did not rerun the large table computation.

~~~sh
set -eo pipefail
python3 -B drift.py | diff -u arithmetic.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Drift.lean | diff -u Drift.log -
~~~

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L9-L19
[trade]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/trade.tex#L51-L54
[start]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/tree.tex#L2-L6
[bias]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L52-L61
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Balance.lean#L67-L79
[numbers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run/Numbers.lean#L13-L27
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Grid.lean#L20-L23
[scale]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run.lean#L55-L77
[loss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Truncation.lean#L102-L113
[call]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule.lean#L44-L57
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L23-L30
[ball]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Balance.lean#L27-L33
