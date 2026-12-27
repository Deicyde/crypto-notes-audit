# Note 199 · Does a projection have the probability that Lean uses?

**The probability assumptions exclude [#23][prior]. There is a subtler issue even with total mass one.** A measurable event in the larger formal domain can have a coordinate projection with inner probability zero and outer probability one. In the paper’s domain those numbers always agree. The proof needs only a smaller measurable event and remains valid in both settings.

In fact the lower bounds in [Theorems 1.2, 9.1 and 10.1][statements] hold simultaneously across all measurable versions of the given function that agree almost everywhere, with a common choice of the witnesses in each theorem. We prove this below by identifying a single version that minimizes every relevant probability. Here we use finite products and finite-valued functions measurable for the product sigma algebra. With a completed measure, take a product-measurable version first, by replacing each of the finitely many level sets with a measurable set equal to it almost everywhere and resolving ties in a fixed order.

## Which probability?

Write the input as $(x,y)$, with $y$ the coordinates indexed by $Q$. Let $A_b=\{(x,y):f(x,y)=b\}$, and define subsets of the outside space by

$$
E_b=\{x:\exists y,\ (x,y)\in A_b\},\qquad
L_b=\{x:\mu_Q((A_b)_x)>0\}.
$$

The [formal definition][definition] uses the entire fiber, including points of probability zero. It returns one minus the outer measure of the complement of the cylinder over $E_b$. For probability measures this equals the inner measure $i_b$ of $E_b$. Indeed, measurable subsets of $E_b$ lift to measurable cylinders. Conversely, each section at fixed $y$ of a measurable subset of the cylinder lies in $E_b$, so integrating their measures gives the reverse inequality. [Lean also produces a measurable subset attaining the value][sanity]. At total mass two the subtraction from one fails, but every use in the three theorem statements requires probability measures.

By integration, with $p_b=\mu(A_b)$ and $l_b=\mu_{-Q}(L_b)$, we have

$$
0\le p_b\le l_b\le i_b\le o_b\le1,
$$

where $o_b$ is the outer measure of $E_b$. The middle distinction is real even for the paper. On the unit square take the diagonal and let $Q$ be the second coordinate. Every vertical section is a singleton. Then $p_b=l_b=0$ but $i_b=o_b=1$. Replacing the diagonal by the empty set changes no values off a null set and reduces the last two numbers to zero.

## Why completion is sufficient in the paper

The [paper][spaces] takes Borel functions on countable discrete factors or unit intervals and uses the completed product measure. A Borel level set in this finite product is [analytic][analytic], and so is its continuous projection. Here is the measure step explicitly.

A nonempty analytic projection is the [continuous image][baire] of the space of infinite sequences of natural numbers. For every finite prefix $s$, write $D_s$ for the image of its cylinder. Surround $D_s$ with a Borel superset $B_s$ of measure equal to its outer measure, by intersecting covers approaching the infimum. Intersect also with the closure of $D_s$ and the parent envelope. Neither intersection loses any point of $D_s$. Since the children cover $D_s$, the part of $B_s$ outside their envelopes is null. Discard all those exceptional sets, a countable union. Every remaining point in the root envelope follows a branch and is in the closure of the image of each of its prefixes. Continuity at that branch forces the point to equal its image. Thus the projection differs from its Borel envelope by a subset of a null set. This suffices for the paper’s completed measure, including for the complement of a projection. No claim that the projection itself is Borel is needed.

## A normalized example beyond the paper

Choose $V\subset[0,1]$ such that $V$ and its complement both meet every positive-measure Borel set. Such a set exists by well-ordering the positive-measure Borel sets and putting two fresh points from each on opposite sides. There are at most continuum many sets and each contains continuum many points. For the latter fact, a positive-measure compact subset can repeatedly be split into two separated positive-measure compact subsets.

Give $V$ its trace Borel sigma algebra and the law $\nu(V\cap B)=\lambda(B)$ for Borel $B$, where $\lambda$ is uniform measure on the interval. This is well-defined because a Borel set missing $V$ is null. Disjoint traces have only null overlaps between their Borel representatives, giving countable additivity. The law is atomless.

On $[0,1]\times V$ the event $x=y$ is product measurable by measurability of the two real coordinates. Its projection is exactly $V$. Every measurable subset of $V$ in the outside Borel space has measure zero, and every measurable cover has measure one. Thus **even completing the product does not make this cylinder measurable**. This is allowed by Lean's arbitrary probability spaces and excluded by the paper's restrictions on the factors. It also explains why treating an arbitrary projection as a measurable event in the sampling step would be unjustified.

The entire chain of inequalities above is sharp. For any $0\le p\le l\le i\le o\le1$ with $p=0$ exactly when $l=0$, take outside coordinate $x$ uniform and inside coordinate $(v,t)$ with law $\nu\times\lambda$. On $[0,l)$ require $t<p/l$, omitting this case if $l=0$. On $[l,i)$ require $t=0$. On $[i,o)$ require $x=v$. Elsewhere take the event empty. Its projection is $[0,i)\cup([i,o)\cap V)$. Integration and the two trace properties give precisely $(p,l,i,o)$. The stated zero condition is necessary by integration.

## Why the proof avoids the problem

The [paper’s sampling lemma][sampling] compares a grid with the projected event. [Lean instead measures positive sections][luck]. The part of $A_b$ over the complement of $L_b$ is null by integration. A finite sampled grid therefore avoids that exceptional part simultaneously for every grid point, $Q$ and $b$. If the grid contains a witness in a fiber, the outside coordinate must then lie in $L_b$. In [the source inequality][grid] the bound is already $l_b+\xi$ at line 74, before the final relaxation to $i_b+\xi$. Maximization over a finite set removes $\xi$.

This transfer is used for [9.1][random] and [10.1][many]. In [1.2][long] the sparse case selects a term from the average. In the dense case the code takes the value at an arbitrary point. To use $l_b$ directly there, choose a value of positive mass instead, which exists for a finite range. With all coordinates inside, its positive-section probability is one. The next argument gives an independent route that requires no change to the proofs.

## One version attains all the minima

For every finite product of probability spaces and every measurable $f$ with a finite discrete range, there is **one** measurable $g=f$ almost everywhere such that, for every $Q$ and $b$, the pointwise projection for $g$ agrees with $L_b$ for $f$ outside an outside-coordinate null set. This works for arbitrary factors. In particular the projection for this version is measurable in the completion.

1. For all level sets $A_b$ and all their positive-section sets $L_b$ on the corresponding subproducts, approximate each in symmetric-difference measure within $2^{-k}$ by finite unions of measurable rectangles at stage $k$. Such approximations exist because the sets approximable in measure form a sigma algebra. Complements preserve approximability, and countable unions reduce to finite unions up to arbitrarily small error by continuity from below.
2. Refine the finitely many sides into a finite partition in each coordinate. For each target set, its density on the product cell containing a point differs from its indicator in mean absolute error by at most $2\cdot2^{-k}$. Indeed the approximating indicator is constant on every cell. Averaging the error on each cell and then applying the triangle inequality gives the bound. Since the errors are summable, the densities converge to the indicator almost everywhere for all targets. In each coordinate send the union over stages of zero-mass cells to one fixed point outside that null union, leaving other points unchanged. Each such map takes a measurable set back to its part off that null union, plus either all or none of the union. Thus the maps are measurable, every cell used below has positive mass, and only a null set is changed.
3. At the resulting point take $g$ to be the first value in a fixed order whose level-set densities have positive upper limit. Such a value exists since the densities sum to one at each stage. This defines a measurable function, equal to $f$ almost everywhere by step 2.
4. For almost every outside point $x$ outside $L_b$, the densities of $L_b$ on its outside cells tend to zero and the coordinate maps leave $x$ unchanged. For **every** choice of inside point, the density of $A_b$ on the full cell is at most that outside density. Indeed $A_b$ lies in the cylinder over $L_b$ up to a null set, and the inside cell mass cancels in the product ratio. Hence $g$ cannot take value $b$ anywhere on this fiber. Conversely, for almost every $x\in L_b$, changing $f$ on a null set leaves the section with positive mass by Fubini. Such a fiber still contains $b$.

For any other measurable version, Fubini preserves all the $l_b$ and each pointwise inner probability is at least its $l_b$. Therefore the same $g$ minimizes all those probabilities at once. Apply the original theorem to $g$ and keep its witnesses. Every term in each finite average can only increase for any other version. This rules out a failure of the theorem caused by null-set choices while explaining why the helper itself can change by one.

## Checks and limits

Run `python3 -B projections.py`. The [checker](projections.py) groups all tables in five small finite models by agreement on the positive support, with all nonempty coordinate supports and nonuniform weights. It independently minimizes each projection over the entire class, then checks that a single coordinatewise replacement attains all those minima. The [results](projections.log) cover 32,885 table and support combinations, 1,771 classes and 17,980 individual minima. The measure arguments are written proofs. The finite test does not certify the infinite example. [Support.lean](Support.lean) verifies the set-theoretic part of the finite-support argument. For any family of nonempty coordinate supports a single replacement agrees on supported inputs and minimizes all the pointwise projections there. On finite discrete probability spaces this is exactly the positive-section event. [Axiom output](support-check.log) comes from `lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Support.lean`. No upstream build was run.

[prior]: ../../follow-up/Further-review.md#6-three-further-domain-checks
[spaces]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/prelim.tex#L5-L11
[sampling]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/messages.tex#L19-L28
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Definitions.lean#L25-L45
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Statements.lean#L46-L73
[sanity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Sanity/Examples.lean#L80-L92
[luck]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/LongMessages/Grid.lean#L21-L55
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/LongMessages/Grid.lean#L59-L99
[random]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/LongMessages.lean#L21-L27
[long]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/LongMessages.lean#L50-L65
[many]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/ManyValues.lean#L183-L188
[analytic]: https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L316-L327
[baire]: https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L183-L187
