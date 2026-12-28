# Note 211 · How often can the actual expansion miss the halving target?

**On the same polynomial draw, two legal Taylor expansions can put the remainder on opposite sides of the halving target.** Other draws can force the entire map into the remainder, whatever the choice of coordinates. We calculate the exact probability below. [Proposition 6.1][claim] asks for halving in expectation, and [the proof of Theorem 1.1][repeat] uses exactly that. Both survive.

This test uses the [original sweep][sweep], including the shared random evaluation point. It does not rely on the [more general records](Lifts.md) admitted by the entropy conditions.

## One map and its four possible outcomes

Take $k=3$, $d=2$, a field of size $q\ge 4^9$ and $m\ge2$. Take $b$ disjoint copies of the bilinear map

$$
(x,y)\longmapsto x_1y,\qquad x,y\in K^m .
$$

Concatenate the outputs to get $F$. Equivalently, pair each output with a third vector and sum to get the [trilinear form][map]. A block vanishes with probability $q^{-1}+(1-q^{-1})q^{-m}$. Write $r_0$ for minus its base-$q$ logarithm. Then $1/2<r_0<1$ and $F$ has analytic rank $r=br_0$.

In a block write $a$ for the first coordinate of the initial first argument and $(c,v)$ for the first scalar and the entire second vector after evaluation. Then $av=cv=0$. Ignoring unused coordinates, the [enlarged equations][system] are $(xy,ay)=0$ with $x$ now scalar. The derivative at $(c,v)$ sends

$$
(h,z)\mapsto(vh+cz,az).
$$

Write $s$ for its rank and $l$ for the sum of the two diagonal ranks. Set $A=q^m/(q^m+q-1)$ and $e=A(1-q^{-1})q^{-4m}$.

| Case | Event | Probability | $l$ | $s$ | Defect |
| --- | --- | ---: | ---: | ---: | ---: |
| S | $a\ne0$ | $1-A$ | $m$ | $m$ | 0 |
| R | $a=0$, $v\ne0$ | $A(1-q^{-m})$ | 1 | 1 | 0 |
| E | $a=0$, $v=0$, $c\ne0$ | $e$ | 0 | $m$ | 0 |
| D | $a=c=0$, $v=0$ | $p=Aq^{-m}-e$ | 0 | 0 | $t_0$ |

Here is the count for [Lean's actual sampling law][law]. A uniform zero has $a=0$ with probability $A$. Given this event, each of the $m$ entries of the second polynomial uses the four monomials $1,\tau_1,\tau_2,\tau_1\tau_2$ by the [degree bounds][degrees]. The whole polynomial vector is zero with probability $q^{-4m}$. Its value at any fixed point is zero with probability $q^{-m}$. A nonzero polynomial vector forces the first scalar polynomial to be identically zero, since the polynomial ring is an integral domain. Otherwise that scalar is free and its evaluation uniform, even with the first cutoff of 1024. The laws factor across blocks conditional on the evaluation point, and the table does not depend on that point. Thus the cases are independent across blocks.

For the [defect][defect], work in $K[\epsilon,\eta]/(\epsilon^2,\eta^2)$. In S and E a unit scalar forces the perturbed vector to vanish. In R a unit vector entry forces the perturbed scalar to vanish. Each leaves exactly the full number of free coefficients predicted by $s$. In D only the coefficient of $\epsilon\eta$ matters. It requires $h_1z_2+h_2z_1=0$ for two scalar changes and two vector changes. If both scalars vanish the constraint disappears. Otherwise it costs $m$ independent equations. Hence

$$
q^{-t_0}=q^{-2}+(1-q^{-2})q^{-m},\qquad 1<t_0<2 .
$$

## The best possible remainder in each draw

Let $D$ also denote the number of blocks of type D. Among the [Taylor expansions of Section 4][expansion], followed by the [specified embedding and projection][restrict], the minimum analytic rank of the remainder is **exactly $Dr_0$**.

* **Lower bound.** Every row from a D block has zero linear part. Hence none of the selected components $g_i$ can come from such a block. Restrict both arguments to the D blocks alone. The other blocks stay at the expansion point, so every $g_i$ vanishes throughout that restriction. The [main term][split] is therefore zero there. The remainder contains the direct sum of all D blocks as a restriction, giving the bound by [monotonicity][map].
* **Attainment.** Work block by block. In S select all $ay$ coordinates. In E select all $xy$ coordinates. In R select $xy_j$ with $v_j\ne0$. Complete these using the original free coordinates, keeping every coordinate of D. Setting the selected components to zero forces the entire system of each non-D block to vanish locally by the same unit argument. The remaining series is exactly the system on D. Its mixed derivative after projection gives just those blocks.

The lower bound holds even for the [Lean expansion record][record] with the stated dimensions. If a vector $h$ lies in the common kernel of the selected linear parts and the complementary forms $w$, evaluate the expansion at the base point and at its displacement by $\epsilon h$. Both have the same zero output. Injectivity on deformations with the same $w$ then forces $h=0$. The stacked square matrix is invertible, so the selected rows are independent.

This statement fixes the Taylor method and the paper's restriction. The abstract [existence statement][lean] allows other splittings. When every block is D, even that distinction disappears for the bounds at the sampled zero. The Jacobian vanishes, so the bound $3s$ on partition rank forces the main term to vanish.

## Same sample, different verdicts

Take three blocks in order R,E,D. For example, start at zero, use constant second polynomials $(e_1,0,0)$ and constant first scalars $(0,1,0)$, where $e_1$ is a coordinate vector. This has positive probability. The fitted linear parts in R and E span the coordinates $x_R,y_E$ respectively, with variables now denoting displacements. The blockwise choice above leaves $x_D y_D$, of rank $r_0<r/2$.

Keep exactly the same selected components. In the complementary coordinates replace $x_D,y_D$ by

$$
x_D+y_{E,1},\qquad y_D+e_1 x_R .
$$

These are still valid coordinates since only pivot variables have been added. When the selected equations vanish near the base point, $x_R=y_E=0$, so the residual series on D is still the product of the two new coordinates. Take the mixed derivative with the first direction in the first argument and the second in the second argument. Now the restricted remainder on D is

$$
x_D y_D + e_1 x_R y_{E,1}.
$$

It is zero with probability $q^{-1}(2q^{-1}-q^{-2})+(1-q^{-1})q^{-m}$ by conditioning on whether $x_D=0$. That is less than $3/q^2<q^{-3/2}$, so its analytic rank exceeds $3/2>r/2$. The claim concerns the paper's allowed choices. It does not presume which witnesses Lean chooses.

## An exact stress test of both estimates

The minimum remainder exceeds $r/2$ exactly when a binomial variable with parameters $(b,p)$ exceeds $b/2$. At $q=2^{18}$, $b=3$, $m=17$ the probability is $3p^2-2p^3$.

* In the ordered outcome E,D,D the diagonal ranks are all zero but $s=17$, so $3s=51>16r$. Simultaneously the defect is $2t_0$ and even the optimal Taylor remainder has rank $2r/3$. This outcome has probability between $2^{-1837}$ and $2^{-1836}$. The bound $3s$ overestimates the true cost of the main term. The blockwise choice uses only one product.
* The outcome D,D,D forces the entire remainder and has probability between $2^{-919}$ and $2^{-918}$. For any $b$, one E followed by $b-1$ D blocks retains at least $(b-1)/b$ of the rank and has excess $m$.

Even simultaneous **positive** excess and defect can be common. For $b=4q^{4m+1}$, both cases E and D occur with probability at least $1-2\exp(-q)$ by the union bound, since $e>q^{-4m}/4$ and $p>q^{-m}/4$. That says nothing about their size compared to the total rank.

The [published estimate][budget] charges both losses in expectation. Per block the exact combined charge is

$$
3\,\mathbb E(s-l)+\mathbb E t=3me+pt_0\le 6q^{-8}+2q^{-2}<r_0/2.
$$

Here $m q^{-4m}\le2q^{-8}$ for $m\ge2$. Also $\mathbb E s\le1+2/q+2q^{-8}$ since $m(1-A)\le m q^{1-m}\le 2/q$. Thus $3\mathbb E s<4<16r_0$. Both estimates add over blocks. The optimal Taylor choice has expected remainder rank $pr$, and even the general defect allowance suffices. [Lean averages the two costs][lean] before applying the [worst-ratio argument][formalrepeat]. The proof allows individual draws to fail.

## Checks and limits

[Run the exact checks](systems.py) with `python3 -I -B systems.py`. The [output](systems.log) covers six small prime-field controls, enumerating the second polynomials and points, derivative images and all deformations of the active variables. They also evaluate the two complementary coordinate choices directly. The controls test the formulas outside the theorem's field range. Twenty further checks use exact rational probabilities at allowed field sizes, including the threshold. The general argument is by hand.

[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L5-L10
[repeat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/finish.tex#L5-L15
[sweep]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L23-L40
[map]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/prelim.tex#L3-L23
[system]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L68-L86
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L35-L45
[degrees]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Degrees.lean#L11-L18
[defect]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/taylor.tex#L23-L30
[expansion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/taylor.tex#L41-L56
[restrict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/EnlargedSystem.lean#L49-L58
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Taylor/Decomposition.lean#L21-L36
[record]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Taylor/InverseFunction.lean#L111-L136
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L19-L65
[budget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L88-L114
[formalrepeat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Repeat.lean#L27-L45
