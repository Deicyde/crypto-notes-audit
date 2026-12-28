# Note 218 · Can the field hide an essential cover?

**No. Any counterexample over any field of characteristic zero would give an integer one in the same dimension with exactly the same incidences and supports.** This independently verifies the transfer from the [real theorem][real] to the [other fields claimed in the paper][fields]. The integer bound matters. Actual optimal covers can force exponentially large integers to preserve which vertices satisfy each equation.

## A finite reduction

For each equation record its coefficients, its right side and its residual at each Boolean vertex. [Lean's definition][def] only needs which of these numbers vanish. In particular a private vertex, one satisfying only a single equation, remains private. This prevents any two rows of an essential cover from merging.

Take a rational basis of the finite-dimensional rational span of all the entries recorded. Send its basis vectors to $1,T,T^2,\ldots$ by a rational linear map. Each nonzero entry becomes a nonzero polynomial. Choose an integer $T$ outside the finitely many roots. Since the Boolean coordinates are rational, each new residual is exactly the image of the old residual. Hence it vanishes at exactly the same vertices. No embedding of the whole field into the reals is needed.

In fact one can bound every integer coefficient and right side in absolute value by $(n+1)^{(n+1)/2}$. Work one row at a time. For real input we can keep the signs too by skipping the rational projection. Regard the $n+1$ entries of the equation as unknowns. Keep every zero test as an equality, and require every nonzero test with its sign attached to be at least one. Scaling gives feasibility.

If the active constraints do not span, move in a nonzero direction annihilating them. The individual coordinate tests, including the right side, ensure some inactive constraint changes. Choose the direction decreasing one and stop at the first new equality. Its normal is independent of the previous active ones. Repeat until $n+1$ independent constraints are tight. Solve those equations and multiply by the absolute determinant. Cramer's rule gives integers, and every determinant involved has entries in $\{0,1,-1\}$, giving the bound by Hadamard's inequality.

Conversely every integer realization works in every field of characteristic zero. This establishes field independence of the [minimum][lean], without using Note 214 for the transfer. It does not independently prove the real lower bound. For the upper bound [the original construction][upper] also works in positive characteristic. Its private witnesses separate consecutive sums $r$ and $r-1$, whose difference is always one.

## How large must the integers be?

Take $n=2r$ with $r\ge1$. Keep the $r$ equal-pair equations in [the construction][real] and replace the last row by

$$
H_r=0,\qquad H_j=\sum_{i=1}^j 2^{i-1}(x_i+y_i-1).
$$

The highest nonzero summand dominates all earlier ones together. The last equation therefore holds exactly when every pair contains a single one. This is an essential cover with the minimum $r+1$ rows. Every alternating vertex is private to the last row, and changing just one pair to $00$ gives a private vertex for that pair.

Any equation with that last row's exact vertex set must have equal coefficients $w_i$ within each pair, by interchanging $01$ and $10$. Its right side is $\sum_i w_i$. The $2^r$ subset sums of the weights must be distinct. Otherwise the difference of two subsets gives a nonzero vector in $\{-1,0,1\}^r$ making the equation hold at an extra vertex. For integer weights those sums span an interval of length $\sum_i|w_i|$. The least possible sum of absolute values of the **normal** is thus exactly $2(2^r-1)$, attained above. Over a finite field with fewer than $2^r$ elements the trace is impossible.

## Even private vertices alone can force large coefficients

For the preceding cover the unweighted construction keeps the private vertices despite changing overlaps. To rule out this escape, keep $H_r=0$ and use the two equations $H_j=\pm2^{j-1}$ for each $1\le j\le r$. They pick out the first equal pair and whether it is $00$ or $11$. The rows partition the cube, every vertex is private, and the nonnegative cover attains [Saxton's minimum][saxton] of $n+1$.

Consider the row for a first equal pair $11$ at $j=r$. Preserving all private sets forces the same partition, since every vertex is private. In a nonnegative integer realization, the earlier pairs again have equal weights within pairs. Let $S$ be their subset sums and $a,b$ the two final coefficients, which need not be equal. All $2^{r-1}$ subset sums are distinct as before. No difference of two sums can be $a,b$ or $a+b$, since it would allow changing the final pair. Thus $S,S+a,S+a+b$ are disjoint in the integer interval from zero to the right side. That right side must be at least **$3\cdot2^{r-1}-1$**, exactly the value in this construction.

[The replay](traces.py) checks every vertex through 16 variables and enumerates possible weights up to the two minima through 12 variables, after removing symmetries and impossible choices. See [the log](traces.log). The general arguments are written proofs. We did not rebuild Lean.

~~~sh
python3 -B traces.py | diff -u traces.log -
~~~

[real]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/intro.tex#L7-L20
[fields]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/two.tex#L31
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Definitions.lean#L9-L36
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Main.lean#L21-L34
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/UpperBound.lean#L81-L108
[saxton]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Statements.lean#L71-L77
