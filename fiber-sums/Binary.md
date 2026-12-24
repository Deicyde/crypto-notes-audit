# Note 195 · Exact fiber sums throughout a degree range in characteristic two

Use **any** [binary setting of Note 195](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L26), so $q=h^2$ and $h$ is a power of two at least eight. For every $m\ge4$ and every integer $0\le s\le h/4$, set
$$
b=2h-1+s.
$$
At line-degree cap $b$, the sums of solutions over the position fibers are **exactly** all polynomials of degree at most $s$ in each variable. In particular, at $s=1$ this gives the four-dimensional result of [Sum](Sum.md) on the original matrix in every binary setting. Changing $s$ changes the matrix.

The largest possible number of full fibers on which arbitrary simultaneous extension is possible is $(s+1)^2$. The same number is the multiplicity of the regular representation as a direct summand. A specified set of positions works precisely when its evaluation rows $(x^i y^j)_{0\le i,j\le s}$ are linearly independent. The argument establishing these consequences in [Sum](Sum.md) applies without change once the fiber sums are known.

## Attainment

By the [one-fiber extension](https://github.com/Deicyde/crypto-notes-audit/blob/99c419058fef5b22b5406e0121bbfbfd27107989/grid-covers/Degree.md), arbitrary values on a full fiber extend at degree $2h-1$. Choose any $(s+1)$-by-$(s+1)$ rectangle. For each of its positions multiply such an extension by the two Lagrange factors selecting that position, of degrees at most $s$ in their respective variables. Along each line only one factor varies. Adding these products extends arbitrary data on all the indicated fibers with degree at most $b$. Hence the space of fiber sums has dimension at least $(s+1)^2$.

## Upper bound when $h\ge16$

As in [Sum](Sum.md), it suffices to kill the coefficient of $x^e y^0$ for $s+1\le e\le h$ and, when $s>0$, for $e=2h$. Indeed these coefficients vanish on all translates too. For $h<i<2h$ the coefficient $\binom{i}{h}$ is odd. For $2h\le i\le b<4h$ use $\binom{i}{2h}$ instead. The axis swap then gives the same bound in the other coordinate.

Use the [normalized variables](Fiber.md) $D=B-1,\ W=Z-1$. A polynomial with column terms $D^iW^j$ and row expansion one plus terms $B^a Z^k$ works for $e$ when both
$$
i+2j,\qquad h(2a+k)+e
$$
reduce into $[b+1,q-2]$ modulo $q-1$. This is the punctured-line sum test of [Sum](Sum.md), now at cap $b$.

Choose $t$ as the smallest power of two with $t\ge2$ and $2t\ge s$. Thus $t\le h/8$. For $s+1\le e\le h$ take
$$
P=\sum_{r=1}^4 D^{rh/2}W^{(4-r)h/4+t}
+\sum_{r=5}^{2h-1}D^{rh/2}.
$$
The first four column weights are $2h+2t$. The others range from $5h/2$ to $q-h/2$. They are all in the required interval. The geometric sum used in [Fiber](Fiber.md) rewrites this as
$$
1+B^{q-h/2}+
\sum_{r=1}^4 (1+B^{h/2})^r
 \left(1+(1+Z)^{(4-r)h/4+t}\right).
$$
For $B^{q-h/2}$ the shifted row weight reduces to $2h-1+e$. The other nonconstant terms have $a=uh/2$ with $0\le u\le4$, and $2\le k\le3h/4+t\le7h/8$. The lower bound on $k$ follows from cancellation of the constant and the even exponent. The shifted weights reduce to $u+hk+e$, at least $2h+s+1$ and at most $4+7q/8+h\le q-2$.

For $e=2h$ simply take $W^{q/4}=1+Z^{q/4}$. The column weight is $q/2$ and the shifted row weight reduces to $2h+h/4$. Both meet the bounds.

## The field of 64 elements

For $s=0$ the polynomial from [Fiber](Fiber.md) has column weights at least 16 and row weights from 15 through 51. Using shifts $e=1,2,4,8$ kills every positive exponent through 15 by translation and binary digits. For $s=1$ use [Sum](Sum.md) directly. At $s=2$ use the four explicit tests in [the checker](binarymoments.py) for $e=3,4,8,16$. These kill all exponents from three through seventeen by the same argument.

## Reproduction

Run **python3 -B binarymoments.py** and compare [the recorded output](binarymoments.log). This checks the extra finite certificates for $h=8$ and the general construction at sample settings. The proof applies to all binary settings and levels without doing elimination on their matrices.
