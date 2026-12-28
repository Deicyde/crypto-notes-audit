# Note 208 · Is every normalized rank table a mixture of Boolean polynomials of the same degree?

**No. Five bits and a matrix of order four suffice to separate the two classes.** We checked a cubic example where neither the field nor the scalar polynomial has to be fixed in advance. Even a probability mixture of Boolean cubics over arbitrarily chosen fields misses the normalized rank function. Its best mean absolute error on uniform inputs is **1/32**. Its best maximum error is **1/22**. These two optima use different mixtures.

This tests what [Theorem 5.1][matrix] adds to [Theorem 1.1][scalar]. **Both statements pass.** For one Boolean table, the constant term of its sign encoding has absolute value $|1-2\mathbb E f|$. Each nonconstant Fourier coefficient doubles in magnitude. Thus the scalar bound gives the matrix inequality for one table. It extends to mixtures by the triangle inequality on each Fourier coefficient and concavity of $u\mapsto\min(u,1-u)$. That argument cannot cover the following example. The actual proof works with the [image of a projection][image] and the [complementary projection][both]. It does not assume a decomposition into scalar polynomials. The [downstream scalar proof][down] uses matrix order one, in the direction that is valid.

The [formal statements][spec] and [their exports][export] have the intended scope. Degree bounds apply to **entries**. Idempotence is required at Boolean inputs. The quantity measured is the image dimension divided by the order, as a real number. See also the [small-characteristic check](../../v1-audit/208/fields.md) and the [choice of field](../new208/README.md).

## A five-bit test with 22 prescribed values

Number inputs by $x_0+2x_1+4x_2+8x_3+16x_4$. Require a square matrix $P$ with polynomial entries of total degree at most three and $P(x)^2=P(x)$ at every input. Prescribe the following values.

| Input numbers | Required matrix |
|---|---|
| 11, 13, 14, 16, 19, 21, 22, 23, 30 | Identity |
| 1, 2, 4, 7, 8, 12, 15, 18, 24, 25, 26, 28, 31 | Zero |
| 0, 3, 5, 6, 9, 10, 17, 20, 27, 29 | Free |

The [Lean minimum theorem](Classify.lean#L142-L153) proves that the least **positive** order over the complex numbers is four. In every characteristic other than two and five, every solution has order divisible by four. In characteristic two there is no positive-order solution. Over every field where a positive order works, each free position has normalized rank exactly one half. Thus all positive-order solutions give the same real function $F$, with nine ones, thirteen zeros and ten halves. The empty matrix in the source is handled separately. With Lean's division convention its normalized rank is the constant zero and it cannot give this profile.

The [complete list of possible orders](Sizes.md) depends on the field. The minimum is [eight over the reals](Real.md) and [two over a field with 25 elements](Fields.md). For an idempotent, zero rank forces zero and full rank forces the identity. Thus exactly the same minima apply if only the real rank function is prescribed.

### Why no scalar completion works, in any field

Write $Q=2P-I$. Each value squares to $I$. Put $a=Q(10)$, $b=Q(27)$, $c=Q(29)$ and $d=Q(20)$. Multilinear interpolation forces all six coefficients of degrees four and five to vanish. Equivalently one can test the five four-dimensional faces through the origin and the parallel translate of one of them. Taking integer combinations of these equations gives

| Input | Forced value of $Q$ |
|---|---|
| 0 | $b+c$ |
| 3 | $c+d$ |
| 5 | $a+b$ |
| 6 | $-(a+b+c+d)$ |
| 9 | $-(a+b+c)$ |
| 17 | $-(b+c+d)$ |

In a scalar solution, $a,b,c,a+b,b+c,a+b+c$ would all square to one. Subtract the equations for the two overlapping pairs from the triple and add back the one for $b$. This gives $2ac=0$. Since $a,c$ are units, $2=0$. But then $(a+b)^2=0$, a contradiction. This uses no division by two. [Table.lean](Table.lean) checks the arithmetic and [Scalar.lean](Scalar.lean) proves the impossibility for the [actual Boolean degree predicate][def] over **every field**.

The 22 prescribed positions have integral values. To match all of them exactly by a probability mixture, every term of positive weight must match all 22. No such term exists. This also excludes approximation to arbitrary precision, as quantified below.

### Why matrices of order four work

Use the Pauli matrices $X,Y,Z$ and the two-dimensional identity to form
$$
(\Gamma_1,\ldots,\Gamma_5)=(X\otimes I,Y\otimes I,Z\otimes X,Z\otimes Y,Z\otimes Z).
$$
They square to the identity and anticommute in pairs. Take $a,b,c,d$ in order to be $(\Gamma_i-\Gamma_{i+1})/\sqrt2$ for $i=1,2,3,4$. Every sum over a consecutive interval telescopes to a difference of distinct generators divided by $\sqrt2$, hence squares to the identity. Use the displayed table on the remaining six free positions and set $P=(I+Q)/2$.

The six high-degree equations now hold identically, entry by entry. This last step matters because squaring to the identity at 32 points alone says nothing about degree three. [Degree.lean](Degree.lean) proves an exact recursive criterion for the original [cube degree definition][degree]. Fix the first bit to zero and bound the degree of that slice by the original budget. Bound the difference of the two slices by one less. At degree zero the slices must agree. [Projection.lean](Projection.lean) uses this criterion to produce actual matrices of multivariate polynomials. [Gamma.lean](Gamma.lean) checks the displayed generators and all ten interval identities.

### Why no smaller positive order works over the complex numbers

The ten interval squares determine anticommutators. Adjacent operators satisfy $uv+vu=-I$, while nonadjacent ones anticommute. The four operators
$$
a,\quad c,\quad p=a+2b+c,\quad q=a+2b+3c+4d
$$
anticommute in pairs, with squares $I,I,2I,10I$. On the $+1$ eigenspace of $a$, the operators $cp,cq$ preserve the space, are invertible and anticommute. Comparing the determinants of their products in opposite orders gives even dimension. The two eigenspaces of $a$ have equal dimension because $c$ exchanges them. The whole dimension is therefore divisible by four.

Label each consecutive sum $w$ by its endpoints in the chain of five vertices. Any pair disjoint from those endpoints gives an involution that anticommutes with $w$. It exchanges the two eigenspaces of $w$, so each associated projection, with either sign, has half the total rank. [Clifford.lean](Clifford.lean) proves this in all characteristics except two. This step does not require that $10$ be invertible. [Classify.lean](Classify.lean) derives the interval hypotheses from the polynomial matrix and proves the rank formula with the original `normalizedRank`.

## Exact approximation errors

Write $S$ for the 22 fixed inputs and $T$ for the ten free ones. Every scalar Boolean cubic misses at least one point of $S$. Since $F$ is zero or one there, the sum of the absolute errors on $S$ is linear under mixing. The sum is at least one, giving lower bounds $1/32$ for the uniform mean and $1/22$ for the maximum.

The bounds are attained. [check.py](check.py) tests every one of the $2^{10}$ fillings with the pins intact and after each individual flip. It computes all multilinear coefficients by integer differences. A Boolean table occurs in some field exactly when the gcd of the six high coefficients is zero or greater than one. In the latter case any prime divisor works.

* **Mean error.** Flip any one of the 16 odd-Hamming-weight pins. There are exactly 32 valid fillings, all available over the two-element field. Their uniform average gives one half at every free point. The sole error is one at the flipped pin.
* **Maximum error.** Give each choice of flipped pin weight $1/22$. For each of the six even-weight pins there is a single valid filling, available in characteristic three. Summing these six fillings on $T$ in increasing order gives $(2,0,2,2,2,2,2,4,2,4)$. For each odd-weight pin use its 32 fillings, weighting each by $11/256$ if its value at input number 3 is one and $5/256$ otherwise. Exactly sixteen of the fillings give each value there. With each other free bit the two values are pairwise balanced, so the reweighting leaves those other means at one half. Across the 16 odd choices this puts total weight 11 at input 3 before dividing by 22. Its error is zero. Every other free point and every prescribed point has error exactly $1/22$.

The two-level choice of fields here deliberately enlarges the class of approximants. It does not reinterpret the single-field requirement on any one polynomial.

## How many variables are necessary?

**For every $d\ge3$, the first possible separation from this mixed-field convex hull is at $n=d+2$.** This is a statement about the hypothesis classes in Theorems 1.1 and 5.1. The Fourier inequalities themselves can still both hold.

For the upper example, multiply every entry of the five-bit matrix by a product of $d-3$ new bits. Degree is at most $d$ and idempotence holds on the cube. A scalar mixture giving this function must vanish term by term off the all-ones slice of the new bits. In each term's own field, its unique multilinear representative must therefore contain the product of those bits in every nonzero monomial. On the slice the residual degree is at most three. This contradicts the five-bit test. Extra unused bits can be fixed to any values.

Conversely, when $n\le d$, every Boolean table is allowed. Suppose $n=d+1$. For any Boolean table $y$, its only coefficient above degree $d$ is the alternating sum of its values, up to sign. Over the union of fields the only excluded tables have signed sum $+1$ or $-1$. Every one-bit neighbor of such a table is allowed.

For a positive-order idempotent matrix $P$ over any field the alternating sum of $P(x)$ vanishes. Thus the signed sum of $y(x)I-P(x)$ for an excluded table is $\pm I$. The rank of a sum is bounded by the sum of the ranks. Also $\operatorname{rank}(I-P)=R-\operatorname{rank}P$. Dividing by $R$ gives
$$
\sum_x |F_P(x)-y(x)|\ge1
$$
for every excluded $y$. [Cut.lean](Cut.lean) verifies the two rank facts needed here, taking the alternating sum equation as input.

These inequalities suffice. Start with a mixture of cube corners giving $F_P$, for instance its $R$ threshold tables. To remove mass $a$ at an excluded corner $y$, another corner $z$ at Hamming distance $h\ge2$ can absorb up to $(h-1)$ times its mass. The distance inequality guarantees enough total capacity. Replace mass $\lambda$ of $z$ and $(h-1)\lambda$ of $y$ by mass $\lambda$ on each of the $h$ neighbors of $y$ obtained by flipping one differing bit. The mean and total mass stay fixed. All new corners are allowed, so iterating removes every excluded corner.

Over characteristic zero one can even keep the field and use $R$ equally weighted scalar tables. Taking traces gives equality of the two parity sums of the integer ranks. Complement the ranks on odd vertices to make the total $2^{n-1}R$. Split the counts into $R$ Boolean rows of weight $2^{n-1}$, then undo that complement. Each row has alternating sum zero. [Split.lean](Split.lean) checks the splitting and restoration from those count hypotheses.

## Direct check of the Fourier bound

The real level masses of $F$ at levels zero through five are $(7,5,7,11,0,0)/16$. At $\rho_3=1/99$, [the exact computation](expected-python.log) gives
$$
\frac5{16\cdot99}+\frac7{16\cdot99^2}+\frac{11}{16\cdot99^3}
=\frac{4519}{1411344}<\frac7{16}=\min(\mathbb E F,1-\mathbb E F).
$$
Thus this family exercises the wider matrix hypothesis without contradicting the bound. No separation between optimal Fourier constants follows.

## Replay and limits

With absolute paths to the two repositories, Lean 4.34.1 and Python 3.10 or later, run

~~~sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build Shared.Algebra.MvPolynomial.Functions
lake env sh "$AUDIT/audit-dec27/rank208/replay.sh" "$SOURCE" > fresh.log
diff -u "$AUDIT/audit-dec27/rank208/verified.log" fresh.log
~~~

[slices.py](slices.py) copies the three relevant definitions from the pinned Git objects into the namespace of the source, importing its shared polynomial library. The [runner](replay.sh) builds twelve modules from scratch, rejects placeholders and treats warnings as errors. The [74 axiom reports](expected.log) match the [fresh replay](verified.log). Python independently checks the 32 matrices using integer arithmetic in the basis $1,i,\sqrt2,i\sqrt2$ after scaling by four. It also checks the degree, ranks, finite filling counts, both approximation witnesses and the Fourier calculation. A [second exact computation](fields.py) checks the two-row construction over the field of order 25 against the [saved output](expected-fields.log).

Lean proves the five-bit scalar impossibility, the complex and real minima, and the universal rank constraints. The [classification for all fields](Sizes.md) combines Lean lemmas and written arguments. The convex hull deductions, extension to higher degree and parts of the cutoff argument specified above are written proofs. We did not rebuild the paper's general Fourier bound. We make no priority claim for the example.

[matrix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/tex/mass.tex#L3-L10
[scalar]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/tex/intro.tex#L14-L24
[image]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Mass/Conclusion.lean#L52-L66
[both]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Mass/Conclusion.lean#L110-L132
[down]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Polynomials.lean#L15-L49
[spec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Statements.lean#L12-L24
[export]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Main.lean#L12-L16
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Definitions.lean#L46-L57
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/MvPolynomial/Defs.lean#L13-L26
