# Note 164 · What counts as a successful guess?

**Theorem 1.2 survives finding 40.** The [abstract](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/tex/intro.tex#L1-L3) says that even guessing the answer on a random input takes time. There is a one-read program that does strictly better than a coin flip at every input length $n=5N$. Its advantage vanishes as $N$ increases. The [numbered theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/tex/intro.tex#L19-L29) explicitly allows an advantage, and the [formal asymptotic statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Statements.lean#L18-L38) asks for an advantage bounded below by a fixed positive constant.

## Exact optimum for up to four reads

Take five independent uniform elements of a field of size $Q=2^N$, with $N\ge 1$. Let $L$ be the first coordinate in [any ordered binary basis](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Definitions.lean#L64-L81). Read one bit, ignore it and answer zero. The success probability is exactly

$$
1-\frac12(1-Q^{-1})^4.
$$

Indeed, fix the product $Y$ of the last four elements. If $Y=0$, the answer is zero. Otherwise multiplication by $Y$ permutes the field, so the first coordinate of the product with the remaining uniform element is fair. The advantage is positive and at most $2/Q$.

Even with unlimited space, four adaptive bit reads cannot improve on this success probability. Unroll the program as a decision tree. At every reachable leaf, at least one entire factor remains unread. After fixing the leaf and all other factors, this factor is still uniform because none of the queries on the path tested it. The correct answer is either surely zero or fair. Zero is therefore optimal at every leaf. Averaging gives the same bound for randomized programs.

This does not approach a contradiction at the theorem's scale. For $S\ge 1$ we have $n/S\le 5N$. Once $N$ is large, $2/Q$ is smaller than even $\exp(-(5N)^{1/3})$. In particular this holds throughout the stated range $n/S\ge 2^{1000}$, where $N\ge 2^{1000}/5$.

## Can the space fraction be independent of the advantage?

The [proof of the tradeoff](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/LowerBound.lean#L38-L65) fixes the desired advantage $\varepsilon>0$ first. It then takes $M=\max(2^{1000},\varepsilon^{-3})$ and restricts $S\le n/M$. Thus one cannot simply read this choice as a single space fraction for all advantages. Here is an independent argument that justifies the asymptotic order even on $1\le S\le n$, allowing the implied time constant and the starting length to depend on $\varepsilon$.

Conditioned on $Y\ne0$, the product $Y$ is uniform among the nonzero field elements. The linear form $X\mapsto L(XY)$ on the first factor has a uniformly random nonzero binary coefficient vector. Indeed, different multipliers yield different forms, since multiplying by their nonzero difference is onto and $L$ is nonzero. The two finite sets have the same size.

For any fixed last four factors for which this vector has more than $N/4$ nonzero coordinates, a program using at most $N/4$ reads succeeds with probability exactly $1/2$. At every leaf one of those coordinates is unread. Flipping it pairs inputs reaching that leaf with opposite correct answers. The two exceptions have total probability at most

$$
4\cdot 2^{-N}+\frac{4/N}{1-2^{-N}}.
$$

The first term bounds the probability that $Y=0$. For the second, an unrestricted uniform vector has weight with mean $N/2$ and variance $N/4$. Apply Chebyshev's inequality and condition on positive weight. The resulting advantage is at most half the displayed sum, also after averaging over programs.

Consequently every fixed positive advantage eventually requires $T>n/20$, regardless of space. When $n/S<M$, this gives the desired order with coefficient $1/(20\log_2 M)$. When $n/S\ge M$, use the formal tradeoff with coefficient $1/1000$. The smaller coefficient works throughout.

## Which model does the proof cover?

* The [paper's layers](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/tex/intro.tex#L9-L13) can use [Lean's common width](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Definitions.lean#L22-L60) by numbering each layer and filling unused positions with arbitrary legal queries or outputs. Conversely, discard unreachable slots starting from the single initial state. To equalize shorter runs, query any bit and keep the state on either answer. With fixed time, width and input length there are finitely many labeled programs, so grouping outcomes by those labels loses no probability mass.
* The [randomized proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/LowerBound.lean#L38-L45) averages a bound that holds for every program in the support. The [all-length language argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Language.lean#L89-L109) can reuse input bits in the last incomplete block because it starts with a guarantee on **every** input. A uniform average over longer strings alone would not justify that step.
* The [machine application](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Machines.lean#L126-L142) invokes the tradeoff. The reverse implication is unnecessary. The [earlier review of reads versus machine steps](../../resource-counts/Reads.md) concerns that application. Its stream-position accounting cannot invalidate the direct branching-program bound.

## Reproduction and limitations

Run `python3 -B advantage.py` and compare with [the saved output](advantage.log). The [script](advantage.py) checks every ordered basis of the four-element field and all 1,024 inputs per basis. The zero guess succeeds with probability $431/512$. In all 27,126 restrictions fixing at most four bits across the six bases, zero wins or ties. The script also checks the three nonzero linear forms in each basis. These small examples test the interpretation well outside the theorem's numerical range. The arguments above are mathematical deductions and source checks, with no new Lean build.
