# Note 195 · Exactly four full fibers can be prescribed at the original degree

Use the [original 64-element example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L35) with degree **16** at every level $m\ge4$. For a solution $f$ let $S_f(x,y)$ be the sum of all its values above the position $(x,y)$, taken in $\mathbb F_{64}$. Then
$$
\boxed{\quad\{S_f:f\text{ is a solution}\}=
\{a+bx+cy+dxy:a,b,c,d\in\mathbb F_{64}\}.\quad}
$$
Consequently **no five fibers** can all be prescribed arbitrarily, while every two-by-two rectangle of four fibers works. Even among four-point sets the exact distinction is simple. At positions $(x_i,y_i)$, simultaneous arbitrary prescription is possible precisely when the rows $(1,x_i,y_i,x_i y_i)$ are linearly independent. In particular three points on one row already fail.

This answers a finite interpolation question on the actual sequence of covers. It does not give an upper bound of four on the limiting normalized dimension. Many solutions may have zero sum on each fiber.

## Four moment certificates

Write $S=S_f$. Each row or column of $S$ is a sum of line polynomials of degree at most 16. Thus $S$ has a unique representative of degree at most 16 in each variable by grid interpolation. For $e\in\{2,4,8,16\}$ the coefficient of $x^e y^0$ is
$$
\sum_{x,y\ne0} x^{-e} S(x,y).
$$
This follows from the power sums on the multiplicative group of order 63. The only matching exponents are $e$ and zero, and $63^2=1$ in this field.

Use the normalized coordinates from [the one-fiber obstruction](Fiber.md) on $x,y\ne0$, with $D=B-1$ and $W=Z-1$. The monomial $D^i W^j$ is a column constant times $y^{-(i+2j)}$, and $B^a Z^k$ is a row constant times $x^{-8(2a+k)}$. For each $e$ the [certificate](sums.py) gives a polynomial
$$
\sum_{(i,j)\in I_e} D^i W^j
=1+\sum_{(a,k)\in J_e} B^a Z^k
$$
with $i+2j$ and $8(2a+k)+e$ reducing to numbers in $[17,62]$ modulo 63 on their respective index sets. The lists $I_e$ have lengths 23, 11, 3 and 1. The sets $J_e$ are obtained simply by multiplying out $(1+B)^i(1+Z)^j$ and removing the constant term. For instance at $e=16$ the single term $W^9=(1+Z)^9=1+Z+Z^8+Z^9$ works.

Multiply the identity by $x^{-e}f$ and sum over the punctured coordinates on every sheet. The column terms sum to zero column by column because $x$ is fixed there. The nonconstant row terms sum to zero row by row by the shifted weight condition. Hence the displayed coefficient is zero.

## From four coefficients to the whole polynomial

Every translate $S(x+r,y+s)$ is also a fiber sum, since left translation preserves line conditions and shifts the position by $(r,s)$. The coefficient of $x^e y^0$ in this translate must therefore vanish for every $r,s$. If $S=\sum_{i,j} a_{ij}x^iy^j$, that coefficient is
$$
\sum_{i\ge e,j}\binom{i}{e}a_{ij}r^{i-e}s^j.
$$
This is a polynomial identity, since both degrees are below 64. Every $2\le i\le16$ has a nonzero binary digit at one of $e=2,4,8,16$. For that $e$ the binomial coefficient is odd, as follows by factoring $(1+X)^i$ by binary digits. Hence $a_{ij}=0$ for every $i\ge2$.

The same argument applies with the axes exchanged. Explicitly, raise the field coefficients of the matrices to the eighth power, keeping $z$ fixed, and conjugate by the matrix interchanging the two basis vectors. This swaps $u_1(t)$ and $u_2(t)$ since $t^{64}=t$. Thus every fiber sum has degree at most one in each variable.

By the [four-fiber construction](https://github.com/Deicyde/crypto-notes-audit/blob/99c419058fef5b22b5406e0121bbfbfd27107989/grid-covers/Degree.md), arbitrary data above a two-by-two rectangle extend at degree 16. The four sums can therefore be assigned independently. This gives equality with the four-dimensional polynomial space.

## Why the sums determine which fibers can be prescribed

Necessity of the independent-row criterion follows by taking sums. For sufficiency, the finite 2-group $P=H/N_m$ acts by left translation, freely and transitively on each fiber. Let $V$ be the functions on the selected fibers and $U\subseteq V$ the image of restriction. It is invariant under $P$. If $U\ne V$ its annihilator in $V^*$ is a nonzero invariant subspace. It contains a nonzero fixed functional, since on a finite vector space of positive dimension over $\mathbb F_{64}$ all nontrivial orbit sizes are even and zero is fixed. But every fixed functional is a linear combination of the sums on the separate fibers, by transitivity. No such nonzero combination vanishes on $U$ when the evaluation rows are independent. This proves sufficiency.

Equivalently, the largest direct summand consisting of copies of the regular representation of $P$ has **four** copies. For the lower bound, restrict onto the functions on a rectangle, choose a preimage of one point indicator in each of its four fibers and translate them by $P$. These lifts give an equivariant section of restriction. For the upper bound, the operator $\sum_{g\in P}g$ has rank one on each regular copy. Its rank on the entire solution space is four, since it takes precisely the fiber sums repeated across the fibers.

## Reproduction

Run **python3 -B sums.py** and compare [the output](sums.log). The script verifies all four identities as formal polynomials over the two-element field. The transfer to every level and the interpolation criterion are written arguments.
