# One rank function, two minimum orders

For the [five-bit table](README.md#a-five-bit-test-with-22-prescribed-values), the smallest positive matrix order is **eight over the reals** and **four over the complex numbers**. The [real minimum](Real.lean#L145-L157) and [complex minimum](Classify.lean) use the same [degree, idempotence and prescribed values](Projection.lean#L10-L16). The normalized rank profile is identical in both fields. This tests the field quantifier in [Theorem 5.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Statements.lean#L18-L24). That theorem bounds Fourier growth and makes no assertion about minimum matrix order.

## Why four real dimensions cannot work

From the four centered matrices $a,b,c,d$ and their ten interval equations, [orthogonal](Clifford.lean) gives four pairwise anticommuting operators
$$
a,\quad c,\quad p=a+2b+c,\quad q=a+2b+3c+4d
$$
with squares $I,I,2I,10I$. The involution $c$ exchanges the two eigenspaces of $a$. Thus the $+1$ eigenspace has half the total dimension and is nonzero for positive order.

The operators $X=cp$ and $Y=cq$ preserve this eigenspace. They anticommute, with $X^2=-2I$ and $Y^2=-10I$. Pick any nonzero vector $v$ there. If $w=sv+tXv+uYv+zXYv$, then
$$
sw-tXw-uYw-zXYw=(s^2+2t^2+10u^2+20z^2)v.
$$
Over the reals, $w=0$ therefore forces all four coefficients to vanish. The four independent vectors lie in a space of half the total dimension. This proves the [lower bound of eight](Real.lean#L17-L105) with no symmetry or self-adjointness assumption.

## Attainment

Act on $\mathbb C^4$ with the [order-four witness](Gamma.lean) and regard the space as an eight-dimensional real vector space. Restriction of scalars respects addition, multiplication and the identity, preserving every interval equation. [Realification](Real.lean#L107-L129) followed by [polynomial realization](Projection.lean#L68-L76) gives a valid real completion. The lower bound uses the converse passage from the polynomial evaluations to the interval equations in [Classify.lean](Classify.lean).

The Lean minimum theorems prescribe the 22 matrices at the fixed positions. As a further direct consequence, prescribing only their normalized ranks gives the same minima. At positive order, rank zero forces the zero matrix and an idempotent of full rank is invertible, hence equals the identity. The other ten normalized ranks then follow from `Rank208.ranks`.
