# Note 218 · What can one fewer hyperplane cover?

**Theorem 1.1 survives this check.** Let $n\ge1$, $d=\lceil n/2\rceil$ and $s=\lfloor n/2\rfloor$. The minimum real essential cover has $d+1$ hyperplanes. A vertex is *private* to a hyperplane if it satisfies only that equation. Call an uncovered vertex a *hole*.

* With $d$ hyperplanes, if every variable occurs and every row has a private vertex, there must be **at least $2^s$ holes**.
* Removing any row from an optimal essential cover leaves at least $2^s$ holes. Equivalently, **each row has at least $2^s$ private vertices**. The paper's construction attains this for all rows simultaneously.
* Conversely, given $d$ hyperplanes with **exactly** $2^s$ holes, one more hyperplane completes them to an optimal essential cover **if and only if** all variables already occur. The added equation can have integer coefficients and meet the cube precisely at the holes. No private-vertex hypothesis is needed for this converse.

## Specification and dependency

The [paper][paper] requires coverage of all vertices, no covering proper subset, and use of all variables. Lean's [equation definition][def] includes all three conditions and excludes zero normals. It separately [defines hyperplanes geometrically][geom]. The [three minimum statements][spec] and [their proofs][main] agree on the exact count. In particular, the [private-vertex formulation][own] prevents two representations of one hyperplane from inflating the count. The [lower bound][lower] uses the [crowded-set step][crowded] from Note 214. See the [earlier dependency check](../../v1-audit/218/README.md) and [earlier restrictions on full rows](../../proof-scope/FullRows.md).

The first bullet uses the published lower bound to exclude **zero** holes. If coverage held, the private vertices would make the family essential. The following independent argument quantifies the remaining gap. It does not replace the proof that zero holes are impossible under those assumptions.

## Why the gap is exact

Multiply the $d$ affine residuals, left side minus right side. Their product is nonzero precisely on the holes. Replacing powers of Boolean variables by the variables themselves gives a multilinear polynomial of degree at most $d$ on the cube.

Any nonzero function of degree at most $d$ on $n$ bits has support of size at least $2^{n-d}$ for $0\le d\le n$. Induct on $n$. Constants are immediate. Otherwise take a coordinate where the two slices differ. The difference has degree at most $d-1$ on $n-1$ bits. Its support lies inside the projection of the original support. The inductive bound is already $2^{n-d}$.

In a cover, deleting one row exposes precisely its private vertices. In fact no coordinate can occur in just that row. Flipping it at a private vertex would lose the row and leave every other row false. For [the paper's pairing construction][pair], remove the sum equation. All full pairs must be unequal, and a leftover bit must be one, giving $2^s$ choices. If a full pair's equation is removed instead, it must be $00$ or $11$ to miss the sum, while every other pair is unequal and a leftover bit is one. Removing the leftover bit's equation forces that bit to zero. Each count is $2^s$.

## What equality forces

In sign coordinates, a support of size $2^{n-d}$ for a real polynomial of degree at most $d$ has a special form. There are $n-d$ independent signs. Every coordinate is a fixed sign or a copy of one independent sign, possibly negated. Each independent sign occurs at least once.

To see this, continue the induction above. If the function is constant and extremal then $d=0$. Otherwise write $g=f_+-f_-$ for the nonzero slice difference. Equality forces the projection of the original support to be injective, with image exactly the support of $g$. By induction the image is parameterized by $s=n-d$ independent signs $y$. Write $z(y)$ for these $n-1$ old coordinates. Choose one representative coordinate for each free sign.

Put $h(y)=g(z(y))\prod_j z_j(y)$. For every proper subset $A$ of the free signs,

$$\sum_y h(y)\prod_{i\in A} y_i=0.$$

Indeed, up to sign this is the sum of $g$ against the product of all old coordinates except the representatives in $A$. That product has degree $n-1-|A|>d-1$. Products of distinct coordinates are orthogonal on the sign cube, since any sign occurring just once cancels when summed. Hence $h$ is a nonzero multiple of $\prod_i y_i$.

Let $I(y)$ indicate that the original support uses the positive slice over $z(y)$. Injectivity gives $f_+(z(y))=I(y)g(z(y))$. The same calculation with $f_+$ of degree at most $d$ shows that $Ih$ has zero coefficients on subsets of size below $s-1$. Multiplying by $\prod_i y_i$ complements index sets, so $I$ has degree at most one. In $I^2=I$, each cross coefficient is twice a product of two linear coefficients. At most one is nonzero. Thus the new coordinate is constant or a signed copy, completing the induction.

## Completing the family

Return to bits. The equality description imposes $d$ relations, each fixing one coordinate or making it equal or complementary to a representative. Their affine integer residuals $r_j$ take values in $\{-1,0,1\}$. Use one hyperplane

$$\sum_{j=0}^{d-1}2^j r_j=0.$$

The largest nonzero summand dominates all smaller ones. So this equation holds exactly on the holes, a nonempty proper subset of the cube. Every old row already has a private vertex. Otherwise deleting it would preserve the holes, contradicting the support bound with $d-1$ factors. The new row preserves all those witnesses. If a variable was missing from the original family, a hole and its bit flip must both lie on any completing hyperplane, forcing that coefficient to be zero. This proves both directions.

The number of private vertices can exceed the minimum. In dimension four, use sign coordinates $a,b,c,u$. The two equations $a+b+c=u$ and $a+b+c=-u$ miss precisely $a=b=c$, with $u$ free. Adding $(b-a)+2(c-a)=0$ partitions the cube into private sets of sizes $6,6,4$.

## Verification boundary

Run `sh replay.sh > verified.log && cmp verified.log expected.log` with Lean 4.34.1 via Elan and Python 3. The [runner](replay.sh) rejects proof placeholders and warnings, checks [16 axiom reports](expected.log), and compares the [finite log](expected-python.log).

[Cube.lean](Cube.lean) proves the degree bound for affine residual products using explicit algebraic laws. [Support.lean](Support.lean) proves the support bound, the equality projection step for a varying first coordinate and the stated hole threshold for lists of residuals. [Completion.lean](Completion.lean) checks integer combination and the private-vertex flip argument. The correspondence to the real equations and the sign-coordinate classification are written proofs. These files import Std and each other, without rebuilding upstream Mathlib.

[check.py](check.py) tests every candidate support of the threshold size through dimension five by integer elimination on the higher-degree sign characters. It checks the coordinate description and the completed trace. It also checks all single-row deletions of the pairing construction through dimension 16.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/intro.tex#L7-L12
[pair]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/intro.tex#L14-L20
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Definitions.lean#L20-L45
[geom]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Definitions.lean#L94-L106
[spec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Statements.lean#L18-L34
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Main.lean#L19-L34
[own]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Arrangements.lean#L121-L152
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/LowerBound.lean#L19-L35
[crowded]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/CrowdedSet.lean#L17-L39
