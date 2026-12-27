# Note 194 · Can finitely many cover tests certify the last attachment?

**No finite cutoff works, even with the same twelve cells and the same fundamental group.** One example passes every cover through ten sheets and every coefficient group with fewer than 23 elements. A cover with eleven sheets and a module of order 23 expose the error. The cutoffs can both be arbitrarily large. This is a test of the proof. **Theorem 1.1 survives** because [Lean matches all the lifts][all] of the final cell, including in the universal cover.

## Exactly which changes break Wall's condition?

Keep the [presentation complex $K$, subcomplex $L$ and sphere $\sigma$][sphere]. Change only the attaching map of the three-cell, from $\sigma$ to $f(t)\sigma$, where $t$ is the [fifth generator][group] and $f$ is any integral Laurent polynomial with $f(1)=1$. Call the result $X_f$. The modified cycle is represented by a sphere by the same Hurewicz argument. The group is unchanged. Sending $t$ to one and the other generators to zero gives a map onto the integers, so $t$ has infinite order.

In the [basis used in the paper][split], the universal cellular chains split as those above $L$ and the two-term summand with boundary $\tau\mapsto f(t)\sigma$. Thus all these spaces have the homology of a circle by augmentation. All fail to have a two-dimensional model by [the same obstruction][obstruction]. Their universal covers have zero homology above degree two. Indeed the only possible kernel is in degree three, and on each orbit of right multiplication by $t$ the boundary is multiplication by $f$ on the integral Laurent polynomial ring, an integral domain.

Yet **$X_f$ satisfies [D(2)][definition] precisely when $f=t^j$ for an integer $j$**. Using left modules and cellular cochains with local coefficients gives

$$
H^3(X_f;M)= M / f(t)M .
$$

Here the denominator denotes the additive image. There are no higher cells. The value of a two-cochain on the basis element $\sigma$ can be any element of $M$, and only this value contributes to the coboundary. Equivalently, the cellular computation follows by filtering the universal cover by its skeleta. Each relative cohomology group with local coefficients is concentrated in the cell dimension by excision on the lifted disks, with one copy of $M$ per downstairs cell. The connecting maps evaluate on the lifted attaching boundaries.

A monomial acts invertibly. Otherwise choose a prime preserving both extreme coefficients. After removing a monomial, the reduction is nonconstant with nonzero constant term, so it has a nonzero root in a finite extension field. Let $t$ act by that root on the additive group of the field and the other generators act trivially. Then the whole field survives in degree three. The cyclic cover whose degree is the order of the root also fails the relative homology test, since its relative boundary matrix is singular modulo that prime.

## Exact first failures

Take any prime $r$ and a prime divisor $p$ of $2^r-1$. The order of two modulo $p$ is $r$, so $p>r$. Set

$$
m=\operatorname{lcm}(1,\ldots,r-1),\quad
h=\operatorname{lcm}(1,\ldots,p-1),\quad
f(t)=1+A(1-t^m)
$$

where $A$ is a positive multiple of $h$ congruent to one modulo $p$. Such a multiple exists because $p$ does not divide $h$.

* **First cover with nonzero relative integral homology, $r$ sheets.** On fewer sheets every cycle of the permutation for $t$ has length dividing $m$. The extra boundary is the identity. On the cyclic $r$-sheeted cover, $t^m$ is a single cycle. Its boundary matrix has determinant $(1+A)^r-A^r>1$, giving nonzero relative homology in degree two. In fact the boundary is injective on *every* cover. A nonzero finite chain has a coefficient of maximal absolute value, and multiplication by $1+A$ there cannot be cancelled by $A$ times another coefficient. Testing only vanishing above degree two would miss the problem even with all covers.
* **Smallest coefficient group with nonzero third cohomology, $p$ elements.** On every smaller finite group of coefficients, multiplication by $A$ vanishes regardless of the action. On the additive group of $\mathbb F_p$ let $t$ act by $2^b$ with $bm\equiv1\bmod r$. Then $t^m$ acts by two, so $f(t)$ acts by zero. All trivial actions pass, including on infinite modules.

The [upstream example][test] already separates trivial from general actions on a different space. The calculation here fixes the actual two-skeleton and gives both thresholds. In the real proof the [sphere][patch] gives exactly one fifth-cell patch in relative homology. The bijection on lifts makes the relative boundary invertible, and the [equivariant argument][equivariance] supplies the required singular coboundaries. The changes above violate that patch condition.

[The arithmetic replay](covers.py) checks all cycle lengths up to the first failure and computes the determinant directly for five pairs of primes. See [results](covers.log). The general argument is written mathematics. We did not rebuild Lean.

~~~sh
python3 -B covers.py | diff -u covers.log -
~~~

[all]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Complex.lean#L79-L101
[sphere]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/complex.tex#L5-L15
[group]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/intro.tex#L13-L20
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/complex.tex#L17-L23
[obstruction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Theorems.lean#L17-L49
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Definitions/Topology.lean#L103-L119
[patch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Complex/Sphere.lean#L115-L160
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Examples/TwistedCoefficients.lean#L4-L10
[equivariance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Background/Homology/LocalCoefficients.lean#L159-L189
