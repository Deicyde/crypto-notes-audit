# Note 208 · Which matrix orders work over a given field?

This is a classification for [one five-bit rank table](README.md#a-five-bit-test-with-22-prescribed-values). It illustrates the field and matrix-size quantifiers in [Theorem 5.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Statements.lean#L18-L24). The theorem puts no restriction on either parameter. Its inequality holds in each case where the table is realized.

Fix a field $K$. The **possible positive orders** are as follows.

| Field | Orders |
|---|---|
| Characteristic two | None |
| Characteristic five, $2$ a square | Multiples of two |
| Characteristic five, $2$ a nonsquare | Multiples of four |
| All other characteristics, $x^2+2y^2=-10$ solvable in $K$ | Multiples of four |
| All other characteristics, no such solution | Multiples of eight |

In particular the minima are eight over the rationals and the reals, four over the complex numbers and two over $\mathbb F_{25}$. Every finite field of odd characteristic other than five has minimum four. Indeed, the sets of values of $x^2$ and $-10-2y^2$ each contain $(|K|+1)/2$ elements, so they intersect.

## Reducing the size by half

An idempotent of rank zero or full rank equals zero or the identity respectively. The prescribed values are therefore necessary even if we only ask for the normalized ranks. [Classify.lean](Classify.lean) rules out characteristic two and proves that all completions in every other characteristic have half rank at each free input. To see the latter directly, label each interval $w$ of the chain $a,b,c,d$ by its two endpoints among five vertices. Another pair of endpoints disjoint from the first gives an involution that anticommutes with $w$, exchanging its eigenspaces. The adjacent and nonadjacent product identities in [Clifford.lean](Clifford.lean) verify this for all ten intervals.

Assume henceforth $2\ne0$. The interval conditions are equivalent to four pairwise anticommuting operators $a,c,p,q$ with squares $I,I,2I,10I$. For the forward implication use $p=a+2b+c$ and $q=p+2c+4d$. Conversely, solve for $b=(p-a-c)/2$ and $d=(q-p-2c)/4$. The square of a linear combination with coefficients $(u,v,w,z)$ in the orthogonal coordinates is
$$
(u^2+v^2+2w^2+10z^2)I.
$$
For each consecutive sum of the original four operators the form takes value one. The integer check in [Sizes.lean](Sizes.lean) multiplies the coordinates by four and gets sixteen, so it also works when $10=0$. The [polynomial realization](Projection.lean) converts these interval identities back into a cubic completion.

Let $U$ be the positive eigenspace of $a$. The operator $c$ identifies it with the negative eigenspace, so in coordinates $U\oplus U$ we have
$$
a=\begin{pmatrix}I&0\\0&-I\end{pmatrix},\qquad
c=\begin{pmatrix}0&I\\I&0\end{pmatrix}.
$$
Anticommutation with both forces $p=\left(\begin{smallmatrix}0&A\\-A&0\end{smallmatrix}\right)$ and likewise $q$ with $B$. The remaining equations are precisely
$$
A^2=-2I,\qquad B^2=-10I,\qquad AB=-BA.
$$
Conversely any such $A,B$ give a solution of order $2\dim U$.

## Determining the remaining dimension

In characteristic five set $B=0$. If $-2$ is a square we can take $A$ scalar, and $-1$ is already a square in this characteristic. Otherwise $A$ makes $U$ a vector space over the quadratic extension obtained by adjoining a square root of $-2$, so its dimension over $K$ must be even. Dimension two is attained by the companion matrix below. [Fields.md](Fields.md) independently derives the order-two criterion using only three coordinates per generator.

In all other remaining characteristics $A,B$ are invertible. Taking determinants in $AB=-BA$ makes $\dim U$ even. The following pair attains dimension two whenever $x^2+2y^2=-10$.
$$
A_0=\begin{pmatrix}0&-2\\1&0\end{pmatrix},\qquad
B_0=\begin{pmatrix}x&2y\\y&-x\end{pmatrix}.
$$
If $\alpha^2=-2$ in $K$, the equation always has a solution. Take $x=(1+z)/2$ and $y=(1-z)/(2\alpha)$ with $z=-10$.

If the equation has no solution, view $U$ as a vector space over $E=K[t]/(t^2+2)$, with $t$ acting by $A$. Then $B$ conjugates scalars, sending $t$ to $-t$. For any nonzero $v$, the vectors $v,Bv$ are independent over $E$. Indeed $Bv=(x+yt)v$ would imply $B^2v=(x^2+2y^2)v$, which is impossible. Their span is invariant under both operators, so the same argument on the quotient makes the dimension over $E$ even. Thus $4$ divides $\dim_K U$. Dimension four always works, using
$$
A=\begin{pmatrix}A_0&0\\0&-A_0\end{pmatrix},\qquad
B=\begin{pmatrix}0&-10I\\I&0\end{pmatrix}.
$$
Taking direct sums gives every listed multiple.

## Scope of the checks

The decomposition, extension-field argument, quotient induction and block constructions above are written proofs. [Sizes.lean](Sizes.lean) checks the ten inverse norms, the split case and the necessary and sufficient two-dimensional companion equations. [Classify.lean](Classify.lean) checks the complex minimum and the order and rank constraints directly on the polynomial predicate. [Real.lean](Real.lean) independently checks the real minimum. All these modules run in the [same replay](README.md#replay-and-limits).
