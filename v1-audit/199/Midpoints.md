# Note 199 · Does a finite grid really suffice for continuous inputs?

**A balanced function can defeat every exact reduction to a uniform finite grid, even when testing just sets of one fixed nonzero size. Theorem 1.2 survives.** We give an independent reduction with an explicit grid size. A counterexample missing the required probability by $\delta>0$ for every permitted choice would already give a monotone finite counterexample on any grid of side $m>n/(2\delta)$. The construction uses conditional probabilities and a deterministic grid.

## Exact transfer can be impossible

The reach probability for $Q,b$ is the chance that changing only the coordinates in $Q$ can force the output to $b$. On general spaces we use the inner probability of this event, as in Lean.

On $[0,1]^n$ with $n\ge3$, take the indicator of $x_1,x_2>1-1/\sqrt2$. Fix **any** $1\le k\le n-2$. Suppose a Boolean function on a uniform finite grid could meet the [paper's inequalities][grid] with zero error for both values and all sets $Q$ of size $k$.

For $Q$ avoiding coordinates 1 and 2, both values have reach probability $1/2$. Their two reach events cover the grid, so both must have probability exactly $1/2$ and be disjoint. Every $Q$-fiber must be constant. Such sets together include every coordinate after the second. Thus the grid function depends only on its first two coordinates and has density $1/2$.

Now take $Q$ containing exactly one of the first two coordinates. The two projections of the grid's ones onto those axes must each have probability at most $1/\sqrt2$, hence **strictly less** by rationality. The ones lie inside the product of these projections, of probability strictly less than $1/2$. This contradiction applies even to grids chosen independently of the original function and without any monotonicity requirement.

## An independent reduction

Start with any product-measurable Boolean function on the [formal probability spaces][statement]. For a set $Q$ and value $b$, count outside points at which the section attaining $b$ has **positive probability** over coordinates in $Q$. This measurable probability is bounded above by [Lean's pointwise reach probability][luck], including on spaces with nonmeasurable projections. See the [earlier comparison](README.md).

Replace each coordinate in turn by an independent uniform variable $t$ on the **open** unit interval. At fixed values of the other coordinates write $w$ for the conditional mass of ones in the old coordinate. Assign one exactly when $t>1-w$. This gives a measurable function by integration, preserves the output law and preserves monotonicity in previously sorted coordinates.

No positive-section probability increases in this operation.

* If the replaced coordinate is in $Q$, integrating it first shows that every outside point has unchanged section mass.
* Otherwise fix the remaining outside coordinates. Write $y$ for the old coordinate and $z$ for the coordinates in $Q$. Let $B$ consist of $y$ where the $z$-section for $b$ has positive mass. By Fubini, for almost every $z$, the set of $y$ giving $b$ is contained in $B$ up to a null set. After sorting, all those sets are intervals at the same end of $(0,1)$, of length at most the mass of $B$. Thus outside one interval of that length, including its inner boundary in the interval, no $t$ can have a positive $z$-section. Integrate over the remaining coordinates.

On the final open cube every pointwise witness already gives a positive section. For one, all strictly larger inside coordinates work. For zero, all strictly smaller ones work. Both boxes have positive volume, and for $Q=\varnothing$ the section has a single possible input. This is why we leave the endpoints out.

Evaluate the resulting monotone function on the $m$ equal-interval midpoints in every coordinate. Couple an outside uniform point to its cell midpoints. If those midpoints admit a grid witness for one, translating the original outside point up by $1/(2m)$ in every coordinate keeps that same witness valid unless a coordinate exits the cube. Translation preserves volume. For zero translate down. The grid reach probability therefore exceeds the original positive-section probability by **at most**

$$
1-\left(1-\frac1{2m}\right)^{n-|Q|}\le\frac{n}{2m}.
$$

The first bound is sharp for this rule. For fixed $Q$, set the output to one if some coordinate outside $Q$ exceeds $1-1/(2m)$. Every grid point gives zero. On the open cube the probability of reaching zero is exactly $(1-1/(2m))^{n-|Q|}$. Sorting leaves this function unchanged.

The estimate holds for all $Q,b$ together. The same error bound survives averaging over $Q=H\cup R$ with any fixed law of $R$. The [finite monotone result][mono] therefore transfers to Theorem 9.1 by taking the maximum over finitely many eligible pairs $(H,b)$ and letting $m$ increase. This is precisely where the [formal limit step][limit] takes the maximum. The [deduction of Theorem 1.2][long] keeps its original constants. This proof handles Boolean outputs and does not replace the separate many-value argument.

## Checks

[The replay](compress.py) computes each compression exactly for 512 weighted Boolean tables, including zero-mass inputs and all interior threshold points. The [log](compress.log) records 32,768 midpoint comparisons, of which 6,100 strictly overshoot the compressed probability. All respect the bound. It also checks the strict area inequality for grid sides through 5,000. The general reduction and impossibility argument are written proofs. We did not rebuild Lean.

~~~sh
python3 -B compress.py | diff -u compress.log -
~~~

[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/messages.tex#L19-L27
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Statements.lean#L48-L65
[luck]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/LongMessages/Grid.lean#L22-L48
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/LongMessages.lean#L22-L27
[limit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/LongMessages/Grid.lean#L82-L97
[long]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/LongMessages.lean#L50-L64
