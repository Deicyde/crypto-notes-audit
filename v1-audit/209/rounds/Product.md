# Note 209 · A later step can change the whole product by an unbounded factor

**Even at $\kappa=1$, where the [first factor always agrees](../Forced.md), the two degree tests can give arbitrarily different products in the same good round.** Fix the lifetimes throughout. At step $b\ge1$ let $r$ be the number of bits freed, $K=\kappa b$, $s=2^{1-K}$ and $M=2^{\min(r,3K)}$. Let $p$ and $l$ be the maximum growth factors for the [paper][test] and [Lean][loss], respectively. The sharp bound for this step is

$$
1\le l/p\le \frac1{s+(1-s)/M}.
$$

For $r\ge3K$ the right side is asymptotic to $2^{K-1}$. It can occur with **all other factors equal**. This gives a lower bound on the worst discrepancy of the entire product, with no claim of optimality for the product.

## Why later steps still have a lower bound on coverage

Choose a [winning monomial][good] $S$ witnessing goodness and put $D=r_j(S)$. No monomial strictly contains $S$, since adding variables does not lower durability and strictly increases size. Immediately before step $b$, take the derivative indexed by $S\cap U_b$, with $U_b$ the variables surviving at least $b$ more rounds. This derivative occurs in the [union][unions] $B_{b-1}(D)$. Its monomial $S\setminus U_b$ has size at most $K-1$ by goodness.

**That monomial is maximal under inclusion.** Its coefficient is therefore unchanged by any assignment of all other bits. Each such assignment leaves a nonzero polynomial on at most $K-1$ bits, hence at least one nonzero value on that smaller cube. The union has measure at least $s$. This improves the estimate from just using the derivative's total degree, which can be larger.

By the [chain inclusion][chain] the expansion of $W=B_b(D)$ has measure at least $s$. The [winning guess][winner] passes the paper's degree test, as does every larger guess in the window. The [window comparison](../../../findings-59-61/Support.md) and the finite union lemma give $l\ge p$. Any strict increase must therefore come from a larger union $V\supseteq W$ at a smaller guess.

Write $w,v$ for the measures of $W,V$ and $t,c$ for the measures of their expansions. Each newly occupied fiber of the $r$ freed bits contains at least a $1/M$ fraction of points of $V$, by restricting the [degree certificate][lean] to the fiber and applying the [Boolean support bound][fact]. Hence $t\ge s$, $pw\ge t$ and $v-w\ge(c-t)/M$. This gives $Mpv\ge Mt+p(c-t)\ge c+(M-1)t\ge c(1+(M-1)s)$. Since $l=c/v$, the bound follows. If the original degree is at most $3K$ there is no gap at this step because every derivative passes.

## Construction at degree $3K+1$

For $K>1$ this is the first degree that permits a discrepancy. At $K=1$ the bound forces equality at every degree. Let $r\ge1$, $h=\min(r,\kappa)$ and $a=\min(r,3K)$. Set $m\ge60b+20$ and $j=m-2b$. The times below are numbers of rounds **after** $j$. The variables in the groups are disjoint except for the indicated overlap.

| Factor | Definition | Remaining lifetimes |
|---|---|---|
| $X$ | product of $K$ bits | $2b$ |
| $Y$ | product of the first $h$ of the $r$ freed bits | $b$ |
| $H$ | product of one minus each of the first $a$ freed bits | $b$ |
| $Z$ | product of one minus each of $K-1$ bits | $\kappa-1$ at time zero and $\kappa$ at each time $1,\ldots,b-1$ |
| $J$ | product of $2K+2$ bits | zero |

Take $Q=H+XZ(1+Y)+ZJ$. It has degree $3K+1\le\kappa m/20$, $Q(0)=1$ and values in $\{0,1,2,3\}$. Absolute lifetimes at most $m$ mean the cap changes nothing here.

The monomial using all bits of $X,Y,Z$ has size $2K+h-1$ and durability $D=2K+h-\kappa$. Indeed, the first $b$ terms in the durability minimum equal $D$, and the minimum over later terms is $2K$. Its score $4K+2h-\kappa-1$ dominates all other scores. Terms from $ZJ$ score at most $3K+1+K-\kappa$, and terms from $H$ score at most $a+\min(a,K)$, which is at most $4K$ if $h=\kappa$ and equals $2h$ as a bound otherwise. All other monomials are subsets of the displayed one.

* **Before $b$.** At step $i$ with $1\le i<b$, guess $D$ needs at least $D-\kappa i$ bits. Exactly that many bits of the winner survive beyond $i$. No derivative contributed by a term of $H$ or $ZJ$ can reach $D$, since those terms have no bits beyond time $b$ and $D>K$. Thus only differentiation by all the winner's surviving bits contributes. The derivative is, up to sign, the product of the complemented $Z$ bits of times at most $i$. Freeing the $\kappa$ bits of time $i$ gives growth $2^\kappa$, the absolute maximum under either test.
* **At $b$.** Only the $X$ bits survive beyond this step. Differentiating by $i$ of them permits guesses through $K+i$, so the paper's window is $1,\ldots,2K$. Above $K$ the union is exactly $Z=1$, since the full $X$ derivative is $Z(1+Y)$. All these derivatives have degree at most $3K$. At or below $K$ the empty derivative adds $Q$, giving precisely $Z=1$ or $H=1$. The paper excludes this guess because $\deg Q=3K+1$, but $H+Z$ certifies the same union in Lean. Its density is $s+(1-s)/M$ and its expansion is the whole cube. Thus $p=1$ and the bound is attained.
* **After $b$.** All intermediate expansions free no bits. At $2b$ only the empty derivative remains, and both tests accept it. No subsequent step changes the product.

## Effect on the theorem

The [three-block argument](../Forced.md) applies unchanged. Add three blocks of $\lfloor\kappa m/20\rfloor$ bits, subtract each block's OR from $Q$, and give those bits lifetime zero. Every polynomial within this degree budget with the same support restricts at round $j$ to a nonzero multiple of $Q$. The discrepancy thus survives choosing a different representative.

For $r=3K$, take the [main-proof parameters][params] $\varepsilon=3^{-\kappa}$ and $n=8\kappa\,2^{24m}$, padding with unused bits. This example does not yield the rare support required for a contradiction. On at least three quarters of the scales each bit is one with probability at most $2^{-6m}$. If the $H$ bits and the auxiliary blocks vanish, the polynomial is positive. Together these use at most $\kappa m/5$ bits. By independence and Bernoulli's inequality the support probability is at least $(3/4)(1-m2^{-6m}/5)^\kappa\ge(3/4)(9/10)^\kappa>1.8\cdot3^{-\kappa}$. The [actual argument][average] bounds expected logarithmic loss. A large factor at one lifetime assignment does not defeat it.

[product.py](product.py) reconstructs coefficients from truth tables, takes all contributing mixed derivatives and checks the entire product for eight cases through $2^{18}$ vertices. At earlier steps the maximum over all guesses already equals the paper's maximum, bounding Lean from both sides. Run `python3 -I -B product.py` and compare [product.log](product.log). The general proof above is a written argument.

[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L65-L79
[loss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Loss.lean#L75-L80
[good]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L19-L29
[unions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L42-L51
[chain]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L53-L59
[winner]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L111-L120
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Unions.lean#L67-L77
[fact]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/facts.tex#L5-L15
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/or.tex#L17-L28
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds.lean#L49-L77
