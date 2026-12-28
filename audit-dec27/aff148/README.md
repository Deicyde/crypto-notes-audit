# Note 148 · Can scalar tests replace the matrix test in Theorem 8.2?

**A two-by-two quadratic projection on three bits over the field of five elements has a rank profile that no common scalar mixture can reproduce.** On the two opposite faces obtained by fixing the last bit, its normalized rank has signed pair coefficients $3/8$ and $-1/4$. For every scalar Boolean quadratic over that field, the two coefficients must agree. Even the two absolute values cannot be reproduced by a common average of scalar ones. The example is minimal in degree, number of variables and positive matrix size.

This tests [Theorem 8.2 in the paper][paper] against [its formal statement and the scalar Theorem 1.4][main]. The matrix proof in [Lean][finish] handles the example. The application to [Theorem 6.6(b)][application] restricts a **scalar** Boolean polynomial and uses Theorem 1.4 on each restriction. It needs no conversion of matrices into scalars. The field extension in the matrix proof preserves both rank and idempotence. The paper assumes positive size. At the extra size zero in Lean the divided rank is identically zero. We found no defect in either conclusion.

## A minimal example

Use the following three matrices over $\mathbb F_5$.

$$
A=\begin{pmatrix}1&2\\0&0\end{pmatrix},\qquad
B=\begin{pmatrix}0&0\\2&1\end{pmatrix},\qquad
D=\begin{pmatrix}3&3\\3&3\end{pmatrix}.
$$

Set $P(000)=I$, $P(110)=A$, $P(101)=B$, $P(011)=D$, and $P=0$ on odd inputs. Each displayed matrix is an outer product $uv$ with $vu=1$, hence an idempotent of rank one. For example $AB$ and $BA$ have different first rows. Since $I+A+B+D=0$, the same table is given by

$$
I(1-x-y-z)+(I+A)xy+(I+B)xz+(I+D)yz.
$$

This is ordinary matrix multiplication for the projection test and [total polynomial degree on the cube][degree] for each entry. [MatrixCase.lean](MatrixCase.lean) checks both requirements and the eight ranks using Mathlib's matrix rank. For the normalized rank $f$ the [pair coefficient][pair] with $z$ fixed is

$$
(f(0,0,z)+f(1,1,z)-f(1,0,z)-f(0,1,z))/4.
$$

Its values are $3/8$ and $-1/4$. On the full cube all three coefficients are $1/16$, giving [level-two sum][fourier] $3/16$. On the two faces the level-two sums are $3/8$ and $1/4$.

[Scalar.lean](Scalar.lean) starts from the same degree predicate. Every monomial of degree at most two misses a coordinate. Thus sums over the four even and four odd inputs agree in the field. For a Boolean scalar, both counts lie between zero and four. Congruence modulo five proves **integer equality**. Rearranging gives equal signed pair coefficients on the two faces, including for any fixed weighted average of such functions. Taking absolute values first also gives equal face sums. [Faces.lean](Faces.lean) checks both numerators and rules out every common linear combination of the signed scalar values over a characteristic-zero field. For the matrix, the corresponding rank totals are five and zero. A trace calculation modulo five cannot distinguish them. This separates the profiles and rules out a proof by one common scalar mixture. It gives no obstruction to a uniform upper bound, or to choosing different scalar descriptions separately on each face.

The finite check enumerates all 625 matrices, all 32 idempotents and all 70 admissible Boolean tables. Holding fixed the identity at zero and zero at the four odd inputs, there are 120 ordered choices for the other three projections. All 120 arise from the displayed triple by changing basis. Each quadratic table is counted exactly by the even-odd test, since its difference up to sign is the coefficient of $xyz$ in multilinear interpolation.

## Why this cannot first happen at degree one

This part is a written argument over any field. Consider an affine family $P(x)=P_0+\sum_i x_i A_i$ of pointwise projections. Pass to a chain of common invariant subspaces with irreducible successive quotients for $P_0$ and the $A_i$. Rank of each projection adds over the quotients. Indeed, a vector of its image lying in an invariant subspace is fixed by the projection and therefore already belongs to the image of that subspace.

On each quotient $A_i^2$ commutes with every generator. It commutes with $P_0$ because the square of the difference of two projections commutes with both. For $j\ne i$, comparing the four corners in coordinates $i,j$ gives $A_i A_j+A_j A_i=0$. Thus $A_i^2$ and $I-A_i^2$ are each zero or invertible, by invariance of their kernels.

Along an edge let the endpoint projections be $E,F$ on a quotient of dimension $m$. The identities

$$
(E+F-I)E=F(E+F-I),\quad (E-F)E=(I-F)(E-F),\quad
(E+F-I)^2=I-(E-F)^2
$$

show that the ranks are equal when $I-A_i^2$ is invertible and add to $m$ when $A_i^2$ is invertible. If any coordinate gives both, the rank is constantly $m/2$ on the connected cube. Otherwise, rank is unchanged on directions with square zero and complemented on directions with square $I$.

In characteristic two, parity of the complementing coordinates is itself an affine Boolean polynomial. In any other characteristic, two distinct complementing directions $i,j$ would give $(A_i+A_j)^2=2I$. Opposite corners of that square therefore have complementary ranks by the second identity. They also have equal ranks by two edge flips, forcing constant rank $m/2$. This leaves only constants and single literals when the characteristic is different from two.

In all cases the rank profile is the sum of $m$ scalar Boolean affine functions on that quotient. If its values are $r$ and $m-r$ according to a bit, use $r$ copies of the bit's complement and $m-r$ copies of the bit. Normalizing after summing the quotients gives a single average of scalar tests. There is no assertion of simultaneous diagonalization. Size one is scalar at every degree. For at most two input bits and degree at least two, every Boolean rank threshold has degree at most two by interpolation, and their sum is the rank. This proves the claimed minimality.

## Rechecking the two cuts on matrices

The earlier [comparison of shifted cuts](../../v1-audit/148/Cuts.md) used a one-by-one matrix. Here exactly one variable remains after fixing the pair. In the basis $1,z-b$ multiplication has diagonal blocks $P(b),P(1-b)$ and lower-left block $P(1)-P(0)$, with the other bits suppressed. The fine cut deletes just the lower-left block. The uncut map restores it. If the free bit has the selected weight $g$, the [image difference][image] at degrees $0\le r<g$ equals

$$
\dim(\operatorname{im} P(0)\cap\operatorname{im} P(1))-\operatorname{rank}P(b).
$$

Indeed an uncut constant output must be attainable at both inputs, and a fine constant output need only be attainable at the base point. At higher degrees the total image dimensions agree. If this bit is fixed or has the other weight, the cut has no effect.

Average the displayed difference over $b$ and the signed pair, and divide by the matrix size. Call the result $c$. With the [paper's free factors][weights] $a_1,a_2$, the total signed correction is $c(a_1-(1+q)a_2)$. Here $c=-1/16$. The paper has $k_0=2$ at degree two. Under its [uniform shift][shift] the two counts 0 and 1 merge at one of three transitions with probabilities $1/2,1/4,1/4$. Lean uses [four transitions][cut] and merges them at the first one. With the [formal factors][factors] $2a_1,2a_2$, divide the [formal sum][scale] by two for the supersets of the pair and by two for the matrix size. The signed totals agree. The [telescoping identity][combine] precedes the absolute-value bound.

**The correction need not be determined by the rank profile.** With a common degree bound $d=3$, compare the constant projection $\mathrm{diag}(1,0)$ with the matrix whose first column is $(1,xyz)^\top$ and second column is zero. Both always have rank one. For the former $c=0$. For the latter the image lines differ exactly when $x=y=1$, giving $c=-1/8$. This difference is compatible with the exact score at $q=1$ because the change of score multiplies the correction by $1-q$.

## Replay and limits

Run the following under the pinned Note 17 Mathlib environment with Lean 4.34.1, Git and Python 3.10 or later.

```sh
lake env sh /path/to/crypto-notes-audit/audit-dec27/aff148/replay.sh /path/to/crypto-notes
```

[extract.sh](extract.sh) narrows the Mathlib import and copies the pinned degree definitions. The [runner](replay.sh) checks 17 axiom reports from the three files against [expected.log](expected.log). [check.py](check.py) computes ranks by elimination and independently compares the corner-rank difference with the image-dimension difference for the three examples. See [finite.log](finite.log). The general decomposition, application to restrictions and connection to the sums are written arguments. This replay does not rebuild the upstream proof.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/exact.tex#L9-L15
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Statements.lean#L100-L110
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Projections.lean#L49-L67
[application]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/LowerBounds/Advantage.lean#L48-L57
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/MvPolynomial/Defs.lean#L14-L26
[pair]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/pairs.tex#L10-L14
[fourier]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Fourier/Definitions.lean#L36-L46
[image]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/idempotents.tex#L82-L95
[weights]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/restrictions.tex#L65-L75
[shift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/restrictions.tex#L3-L15
[cut]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Projections/Cutting.lean#L36-L66
[factors]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Projections/Effects.lean#L22-L32
[scale]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Projections/Scales.lean#L68-L83
[combine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Projections/Scales.lean#L195-L213
