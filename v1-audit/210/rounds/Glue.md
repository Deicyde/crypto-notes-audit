# Why the two maps use different arguments

**Step 1 works.** On an actual input of Theorem 1.3, using the same arguments for the two cuts can give twice the allowed error. The [paper][step] and [Lean][both] use the reflected arguments on the right. For the example below their error is just $1/65{,}536$ of the allowance.

## Do the quotient maps have the required kernels?

The [paper's loss space][paperloss] contains $B=X_b+X_*$. [Lean takes only the image $K_0$ of the relations][loss]. This can omit $B$. Take distinct nonzero $a,b$ and $c=0$ in the example below. Only the first of the three discrepancy spaces is nonzero, so $K_0=0$ while $X_b$ is a line.

The gluing map itself need not have kernel $K_0$. It is the [separate eraser][erase] that has this kernel. Lean [composes the chosen linear map with the eraser][compose]. The result agrees with the projected identity on the first space, with the projected cut on the second and with zero on the third.

Expanding $D(a,b)-D(a,c)+D(b,c)+D(a-b,a-c)$ leaves $-\varphi(b-c)-\varphi(c-b)=0$ by [oddness][sign]. The left map kills the third term. The right map at $(a,a-b,a-c)$ kills the fourth. Since $D(a,a-t)=D(a,t)$, the other two terms give the desired equality modulo $K_0$ and the corresponding row loss. This also works when arguments coincide.

Passing to $K_0+B$ preserves this equality, and the extra cost over $B$ is exactly $\dim(K_0+B)-\dim B$. [Lean's rank inequality][rank] allows arbitrary subspaces. The [one-sided estimate][cost] charges at most $(2+2+1)\varepsilon\rho$ on average. Reflection is a bijection of ordered triples, so the two charges sum to at most $10\varepsilon\rho$. No independence of the charges is needed.

## Exact test of the reflection

Take $G=\mathbb F_2^{18}$, $N=|G|$, and a basis $e_x$ for $x\ne0$. Set $e_0=0$ and $\varphi(x)=e_xe_x^T$. For distinct nonzero $a,b$ the discrepancy has exactly three diagonal entries at $a,b,a+b$. It is zero otherwise. Put $T=(N-1)(N-2)/N^2$, so $\rho=3T$.

On each side use $X_a=\langle e_a\rangle$ and $X_*=0$. For distinct nonzero $a,c$, send $e_a$ and $e_{a+c}$ to $e_a$ and all other basis vectors to zero. This is a [permitted cut][cut] since it kills $e_c$. For $a=c$ or $a=0$ take zero. For $a\ne0,c=0$ project onto $e_a$.

* Replacing the right cut by the one at $(a,c)$ sends the two retained diagonal terms to the same matrix, which cancels in characteristic two. The estimate is always zero. Modulo $X_b$ and $Y_{a+b}$ the mean residual rank is $T$, twice the allowed $T/2$.
* With $(a,a+c)$ on the right, only the term at $a$ survives for distinct nonzero $a,c$. After passing to the quotients the residual has rank one precisely when $a,b$ are distinct and nonzero and $c\in\{0,a\}$. It vanishes on all other triples. The mean is $2T/N$.

[The check](glue.py) groups all ordered triples by their 16 possible linear dependence patterns, weighting each new basis vector by the number of choices outside the previous span. It computes the relation losses, tests the tensor equality even before adjoining the baseline, and checks both costs. [Exact totals](glue.log) include every coincidence.

## Why the spaces qualify even under minimization

Here is a direct check of the [two objectives][min] at $\varepsilon=1/60$. For the second, the space at $b,c$ uses only coordinates $b,c,b+c$. Project any candidate popular subspace onto a set of pivot coordinates on which projection is injective. Each pivot occurs with probability at most $3/N$. The expected dimension absorbed per pivot is therefore below the price $1/3600$. Zero minimizes.

For the first objective, multiply by $N^2$. Our residual cost is one on each ordered pair of distinct nonzero points. For arbitrary competing spaces $A_x$, let $k$ count zero spaces at nonzero points and put $Z=\sum_{x\ne0}(\dim A_x-1)_+$. The dimension charge changes by at least $N(Z-k)/60$. A saving on the residual requires a pair whose three coordinate lines all lie in $A_a+A_b$. Call these **full pairs**, with $F$ their unordered count.

Sample each nonzero point independently with probability $s=1/512$. Among full pairs with both endpoints sampled, count distinct sums outside the sample. Their number is at most the sum of excess dimensions over sampled points. Indeed the spaces at participating endpoints jointly contain the coordinate lines of all these endpoints as well as all those sums. Thus the expected count is at most $sZ$.

For each fixed sum the pairs are disjoint, and none contains its sum. If there are $m$ such pairs, the chance of counting that sum is at least $(1-s)(ms^2-\binom m2s^4)\ge(1-s)3ms^2/4$, since $m\le N/2$. Hence $2F\le8Z/(3s(1-s))\le NZ/120$. This covers the possible saving when $Z\ge2k$.

If $Z<2k$, at most $\min(Z,N-1-k)\le 2(N-1)/3$ nonzero points have dimension above one. Every ordered pair from a zero space to a different nonzero point of dimension at most one costs at least one extra unit. These extra charges total at least $k((N-1)/3-1)>Nk/60$. Together with the bound on $2F$, this proves minimality against arbitrary subspaces.

[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/test.tex#L107-L134
[both]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest/Correction.lean#L86-L123
[paperloss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/test.tex#L76-L101
[loss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest/OneSide.lean#L74-L91
[erase]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest/RankModulo.lean#L39-L61
[compose]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest/OneSide.lean#L169-L176
[sign]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest/Correction.lean#L20-L41
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest/RankModulo.lean#L99-L105
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest/OneSide.lean#L139-L165
[cut]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/test.tex#L70-L74
[min]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/test.tex#L47-L68
