# Note 208 · Exactly which fields admit two rows?

For the five-bit example in [the main comparison](README.md), the prescribed 22 values admit a $2\times2$ pointwise idempotent polynomial matrix of degree at most three over $K$ **if and only if $K$ has characteristic five and contains a square root of two**. Every such completion has normalized rank $1/2$ at the ten other positions. Allowing the field to vary, the smallest positive size for this example is therefore **two**, attained over $\mathbb F_{25}$. Over $\mathbb F_5$ size two is impossible.

This qualifies the [complex minimum of four](Classify.lean#L130-L153). All size claims here concern this pin pattern, equivalently this rank table. For an idempotent matrix, normalized rank zero forces the zero matrix and normalized rank one forces the identity.

[Theorem 5.1 in the paper][theorem] and [its Lean statement][statement] quantify over all fields. They require pointwise idempotence on the Boolean cube and bound the **real** Fourier masses of [rank divided by matrix size][rank]. Neither self-adjointness nor a polynomial identity away from the cube is required. Our two-row witness has exactly the previously tested real rank function, so the same Fourier calculation applies. The [scalar obstruction](Scalar.lean#L28-L37) holds over every field. Thus no convex mixture of Boolean degree-three tables, even allowing each its own field, gives this rank function. Every positive-weight summand would have to match every pin. This distinguishes the scope of the matrix theorem and does not contradict its inequality.

## Necessary conditions

Write $P_i$ for the value at mask $i$, with the least significant bit first. The zero and identity pins are listed in [Scalar.lean](Scalar.lean#L6-L11). Put $a,b,c,d$ equal to $2P_i-I$ for $i=10,27,29,20$ respectively. The [degree equations](Classify.lean#L10-L49) force $2P_0-I=b+c$. In characteristic two this gives $-I=0$, impossible for positive size. The same equations and idempotence imply that **every nonempty consecutive sum** of $a,b,c,d$ squares to $I$.

Let $J(U,V)=UV+VU$. Expanding the consecutive squares gives $J(U,V)=-I$ for neighbors and zero for distinct nonneighbors, by subtracting the two shorter intervals and adding back their overlap. Each generator has an invertible nonneighbor that conjugates it to its negative. It therefore has trace zero since two is nonzero. At size two, write

$$
M(x,y,z)=\begin{pmatrix}x&y\\z&-x\end{pmatrix},\qquad
J(M(u),M(v))=g(u,v)I,
$$

where $g(u,v)=2u_1v_1+u_2v_3+u_3v_2$. Its coordinate matrix $H$ has determinant $-2$. The four triples must have Gram matrix

$$
A=\begin{pmatrix}
2&-1&0&0\\
-1&2&-1&0\\
0&-1&2&-1\\
0&0&-1&2
\end{pmatrix}.
$$

Four triples in three dimensions give determinant zero, but $\det A=5$. Hence the characteristic must be five. If $B$ has the first three triples as columns, the leading principal minor gives

$$
4=\det(B^{\mathsf{T}}HB)=-2(\det B)^2.
$$

Thus $(\det B)^2=-2$ and $(2\det B)^2=2$ in characteristic five. This second condition excludes the prime field.

## A completion in every qualifying field

Take $t^2=2$ in characteristic five. Use the triples

$$
(1,0,0),\quad (2,1,2),\quad (0,1+3t,2-t),\quad (0,-t,2t).
$$

Their Gram matrix is $A$. For example the last neighboring pairing is $7t^2=-1$. For an interval of length $l$, the square of the sum of the corresponding $M$ matrices is $(l-(l-1))I=I$. Write these four matrices as $a,b,c,d$. At each free position set $P_i=(I+W_i)/2$ with the following list.

| Mask | 0 | 3 | 5 | 6 | 9 | 10 | 17 | 20 | 27 | 29 |
|---|---|---|---|---|---|---|---|---|---|---|
| $W_i$ | $b+c$ | $c+d$ | $a+b$ | $-(a+b+c+d)$ | $-(a+b+c)$ | $a$ | $-(b+c+d)$ | $d$ | $b$ | $c$ |

Each $W_i$ is a traceless involution, so $P_i$ is idempotent and neither zero nor identity. It has rank one. The other values are the prescribed zero and identity matrices. [The additive table identity](Table.lean#L51-L59) checks the cubic difference equations for twice this table over any additive commutative group. Divide by two and [interpolate entrywise](Degree.lean) to obtain the required polynomial matrix. A one-row matrix over a field has only Boolean idempotents, already excluded by the scalar obstruction.

## Checks and limits

[Fields.lean](Fields.lean) proves the Gram criterion for triples over any field with $2\ne0$. It uses the three-vector Gram determinant and a four-vector expansion to force $5=0$, then supplies the explicit triples. The conversion between this criterion and matrix completions above is a written argument using the degree and interval results of the main package. In particular this argument does not apply a characteristic-zero rank theorem in characteristic five.

[fields.py](fields.py) computes the three integral determinants, then works with exact pairs in $\mathbb F_5[t]/(t^2-2)$. It checks all 16 anticommutators, ten intervals, 32 idempotents and ranks. It verifies degree exactly three by Boolean differences and evaluates the resulting coefficients back on all inputs. The scalar tables and approximation distances are checked separately in [check.py](check.py).

From this directory with Python 3.10 or later, compare the [finite output](expected-fields.log) with

~~~sh
python3 -I -B fields.py | diff -u expected-fields.log -
~~~

The [package replay](replay.sh) checks the six Lean reports for this module.

[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/tex/mass.tex#L3-L10
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Statements.lean#L18-L24
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Definitions.lean#L46-L57
