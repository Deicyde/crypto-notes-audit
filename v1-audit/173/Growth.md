# Finding 93 · The relative difference in clause counts is unbounded

Fix any allowed $n,k$, for example $n=2,k=1$, and increase $d$. Count ordered clause occurrences in the [specified family](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/lift.tex#L95-L110) and the [actual generator](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Numbering/Program.lean#L24-L82), starting with the same ordering principle. The ratio of the second count to the first grows without bound. Both counts still fit the polynomial-in-$n$ estimate with exponent proportional to $d+1$. The [proof transfer](README.md#why-the-short-proof-still-works) does not require that their ratio be bounded.

## Exact counts for a single lift

Let $z=(V,C)^T$ count the declared variables and clause identifiers at the start of a round. Write $B=V+3C$ for the number of chains and $K=10Mq+1$. The [paper's construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/lift.tex#L11-L49) gives the following counts, denoted by $P(z)$.

$$
\begin{aligned}
V' &= qK[1+V+C+(q-1)B] + KV+3qKC + qB[K^2+2K(K+1)],\\
C' &= qK + 2qK(K^2+qK+2)B + 6qK^2C + KC.
\end{aligned}
$$

The first term of $V'$ counts color bits. The next two count values and the final term counts matchings and their auxiliary variables. In $C'$ the root supplies $qK$ clauses. Each link contributes $2K(K+2)$ split clauses, $2K^2(K-1)$ ordered exclusions and $2qK^2$ color clauses. Each old clause has three chains that also copy a value and one row clause per row. The [splitting convention](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Formulas/ThreeCNF.lean#L51-L61) includes both end clauses.

For the same initial $z$, the generator instead gives $L(z)=P(z)+2qKB(1,0)^T$. At the next step it reads its own **larger** $V'$. For $d=1,k=1,n=2$ the [exact count](indices.log) gives about $1.53\times10^{35}$ additional clauses. That is only about $7.4\times10^{-19}$ of the paper's clause count for those particular parameters.

## Why the discrepancy compounds

All $d$ preliminary lifts use the same $q,M$. Write $P(z)=Az+qK\mathbf{1}$, where $\mathbf{1}=(1,1)^T$, and let $R$ be the largest row sum of $A$. All comparisons are coordinatewise. The entries of $A$ are positive integers and each row sum is at least $qK+1$.

First, both maps preserve a pre-existing factor on the counts shifted up by one. If $y+\mathbf{1}\ge\lambda(z+\mathbf{1})$ for $\lambda\ge1$, then $P(y)+\mathbf{1}\ge\lambda(P(z)+\mathbf{1})$. The difference is at least $(\lambda-1)(A\mathbf{1}-(qK+1)\mathbf{1})\ge0$. This works also for $L$, whose coefficients are larger.

Second, two consecutive lifts starting at the same nonzero $z$ create a factor strictly greater than one. Writing $P^2$ and $L^2$ for composition,

$$
\begin{aligned}
P^2(z)+\mathbf{1} &\le A^2(z+\mathbf{1})\le 2R^2 B\mathbf{1},\\
L^2(z)-P^2(z) &\ge 2qKB A(1,0)^T\ge 2qKB\mathbf{1}.
\end{aligned}
$$

The first line uses $\max(V+1,C+1)\le 2B$. The second keeps only the effect of the first round’s extra variables. Thus each pair of rounds contributes a factor of at least $1+qK/R^2$ on the shifted counts. By the first observation the factors multiply. Any odd remaining preliminary round and the final lift, even though the final parameters differ, preserve the factor already obtained because $L\ge P$.

The final clause counts are positive. Removing the added one only increases their ratio. Consequently

$$
\frac{C_{\rm Lean}}{C_{\rm paper}}\ \ge\ (1+qK/R^2)^{\lfloor d/2\rfloor}.
$$

The lower bound can grow extremely slowly. Its point is to rule out a constant-factor argument for identifying the two printed families. This calculation concerns the concrete constructions, independently of which other clause lists the renaming predicate in finding 34 accepts.

## Reproduction

Run [`python3 -B growth.py`](growth.py) alongside [indices.py](indices.py) and compare [growth.log](growth.log). The checks use integer arithmetic for 960 combinations of parameters and starting counts, followed by the actual family for three choices of $n,k$ through $d=30$. The unbounded conclusion is the argument above.
