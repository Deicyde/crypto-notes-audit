# Note 151 · Does a jump survive if the variables are fixed in the wrong order?

**The order matters, and the proof gets it right.** At the edge of the [near-middle range][near], the expected cost can be exponentially small where a direct application of the [middle-layer survival inequality][survival] would predict growth. Both the [paper][paper] and [Lean][move] first move the jump to the center of a smaller cube. We checked the comparison at the rate actually chosen for that smaller function.

## A threshold that almost always disappears

Let $n=4k=2^j$ with $j\ge12$, and take $f(x)=1[|x|>k]$. This is strict majority on $6k$ bits with $2k$ ones fixed. It [jumps][jump] between layers $k-1$ and $k+1$. Under the [restriction law][law], let $A,B$ count fixed ones and zeros. If $A>k$ then $f$ becomes constant, which costs [zero parity leaves][size]. For every $0\le p\le1/4$ the probability that a bit is fixed to one is at least $3/8$. Hence

$$
\Pr[A\le k]\le 2^k\mathbb E[2^{-A}]
\le 2^k(13/16)^{4k}=(28561/32768)^k<(7/8)^k.
$$

Even the rare nonconstant outcomes cannot rescue the expectation. Any threshold on the number of ones among $2^j$ bits has an ordinary formula of size at most $2^{j(j+3)/2}$. To test whether the sum reaches $t$, split into halves and OR over $i=0,\dots,2^{j-1}$ the conjunction of “left reaches $i$” and “right reaches $t-i$”. The number of subformulas is at most $2^{j+1}$, giving the bound by induction. [Restriction and allowing parity leaves][upper] cannot raise this cost. Since $j(j+3)/2\le k/10$ from $j=12$ onward and $(7/8)^6<1/2$,

$$
\mathbb E L^\oplus(f|_\rho)<2^{-k/15}.
$$

This includes **every rate tried in the shrinkage proof**. Its [chosen rate][chosen] is [at most][rates] $\gamma\le\eta^2\le1/4$ by the [parameter bounds][params]. Once $p^2k\ge16$ and $k>10^{44}$, the inequality $(pk)^2\le2\cdot10^{44}\mathbb E L^\oplus(f|_\rho)+8k$ would therefore be false here. Its actual hypothesis requires **$2k$ inputs**.

## The comparison that is used

[Keep the $2k$ variables with fewest occurrences][rare] and set the rest to zero. The resulting formula has at most half the original leaves in this example and computes strict majority on $2k$ bits. For any function with the same jump, the two specified layers still disagree.

Choose $p$ by [Theorem 3.1][shrink] for this new function. The largest radius recoverable from the specified layers by [fixing further variables][embed] is $r=(k-\max(A,B))_+$. For positive radius one must bring the fixed counts to $k-r$ of each kind, and this always suffices. Now each count has mean $(1-p)k$ and variance at most $k/2$. Chebyshev and a union bound give

$$
\Pr[r\ge pk/2]\ge1-4/(p^2k)\ge3/4
\qquad (p^2k\ge16).
$$

On this event the [middle-layer estimate][embed] gives $10^{44}L^\oplus\ge r^2$, so $10^{44}\mathbb E L^\oplus\ge3(pk)^2/16$. The [actual comparison][compare] takes $M\ge1$, $p\ge1/M$ and $k\ge10^{45}M^3$ in its large case. These imply $p^2k\ge10^{45}$ and $M\le(pk)^2/(10^{45}k)$. Writing $X$ for the ordinary minimum leaf count of the trimmed function times the shrinkage parameter $\varepsilon$, the upper bound $\mathbb E L^\oplus\le p^2X+M$ now gives $k^2\le10^{45}X$ as required. The [majority application][main] uses $k=\lfloor n/2\rfloor$, so it drops at most one input. No counterexample to Theorem 1.2 results.

## Exact check

At $k=2048$ and $p=1/4$, the untrimmed expected cost is below $2^{-319}$, while the trimmed function is nonconstant with probability above $1-2^{-195}$. This rate illustrates the boundary of our estimate. The general argument covers the much smaller rates used by the proof. [Python](survive.py) counts nonconstant outcomes by subtracting $\Pr[B\ge n-k]$ from $\Pr[A\le k]$ and checks the formula and radius exhaustively through eight inputs. Run `python3 -I -B survive.py | diff -u survive.log -` for the [transcript](survive.log). The general bounds above are written proofs.

[near]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions.lean#L92-L102
[survival]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions/Survival.lean#L28-L46
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/reduction.tex#L45-L55
[move]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions.lean#L58-L90
[jump]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Definitions/Functions.lean#L52-L54
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/RandomRestriction.lean#L9-L16
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Definitions/Formulas.lean#L8-L28
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Background/FormulaSize.lean#L163-L180
[chosen]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityShrinkage.lean#L85-L104
[rates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityShrinkage/Scales.lean#L16-L21
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityShrinkage/Parameters.lean#L51-L73
[rare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Background/RareVariables.lean#L54-L71
[shrink]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Statements/Formulas.lean#L19-L25
[embed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityLeaves.lean#L83-L114
[compare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions.lean#L23-L56
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions.lean#L135-L141
