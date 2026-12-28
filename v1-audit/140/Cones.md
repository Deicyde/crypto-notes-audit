# Note 140 · Can free flips or tied costs break the determinant step?

**No.** In the proof of the influential variable theorem, a coordinate can have expected weight zero. The [level argument][level] prices flips in proportion to those expectations. We checked the [determinant inequality][lemma] independently for **all nonnegative real costs** in dimensions up to four. The check includes arbitrary shortcut sets chosen separately at each point.

## Eliminate the thresholds and shortcuts

Fix the set $A$, a member $s$ and a shortcut set $Q$. Record every set of flips $S$ such that either

* $S\subseteq Q$ and flipping $S$ from $s$ leaves $A$, or
* $S\cap Q=\varnothing$ and flipping $S$ from the antipode of $s$ enters $A$.

There is at least one record. Flipping $Q$ from $s$ reaches the same point as flipping its complement from the antipode. The **least** recorded cost is exactly the **largest** permissible threshold $\kappa(s)$, since both tests use a strict cutoff. The [Lean statement][formal] omits nonnegativity of the thresholds. Replacing negative thresholds by zero preserves both tests, so this omission cannot affect the result.

Maximize the least cost over all choices of $Q$, separately for each $s$. The resulting sum bounds all possible left sides, and the choices attain that sum simultaneously. [The check](cones.py) translates each point being scored to zero, then eliminates shortcut sets as violations arrive in increasing cost order. The last elimination gives precisely the desired maximum. The right side counts each exiting edge once from its endpoint in $A$.

## Why finitely many cost vectors suffice

Order the costs of **all** subsets of coordinates. On the closed cone defined by one such ordering and nonnegative coordinates, each maximum of minima above is linear. Ties do not affect its value. The boundary cost is linear too. Intersect the cone with the simplex where costs sum to one. Every vertex has at least $m-1$ independent active homogeneous constraints in dimension $m$, in addition to the normalization. Their normals have entries in $\{-1,0,1\}$ since they compare two subset sums or set a coordinate to zero. Enumerating all such independent rows and taking their signed maximal minors gives all required directions. The identically zero vector is immediate. This reduction works even on lower-dimensional cones.

Permute coordinates to sort each direction and keep one copy of each set $A$ up to translation. For dimension four, 12 directions and 4,336 sets give 52,032 comparisons, including 1,123 equalities. The separate three-dimensional check gives 184 comparisons. Any lower-dimensional counterexample would extend to four dimensions by adding unconstrained bits at zero cost, ignoring them in the shortcut sets and repeating the thresholds. Both sides then scale by the same factor.

Run **python3 -B cones.py** and compare [the output](cones.log). This finite calculation does not prove the assertion in higher dimensions. The [general proof][general] chooses a least-cost monomial and bounds its exponents coordinate by coordinate. [The call site][call] uses the resulting weighted inequality. In the printed probabilistic argument a zero expected weight requires no division by zero. The corresponding nonnegative weight is zero almost surely, so the strict event that it exceeds its price has probability zero.

[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/determinant.tex#L5-L22
[level]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/variance.tex#L25-L42
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Statements/ProductSpaces.lean#L23-L35
[general]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Determinant.lean#L18-L33
[call]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Concentration/OneLevel.lean#L99-L112
