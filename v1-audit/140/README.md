# Note 140 · Can the determinant argument lose its lowest terms?

**Yes, even on a level set used in the variance proof.** A term in the original determinant expansion can cost less than a sixth of the required lower bound. All the terms that cheap cancel. The proof survives because it bounds the coefficients **after** a change of columns. We checked the change of columns and the connection to [the influential variable theorem][theorem]. This is a test of a proof step, not a counterexample to the step as proved.

## An actual hybrid cube

Take independent uniform bits $(H,j,k,c_1,\ldots,c_m)$, initially $m=12$. Unless every $c_i=1$, use $f=1-H$. When all are one use
$$
f=(1-H)(1-k)+H(1-j).
$$
This polynomial function takes values in $\{0,1\}$ and has degree at most $m+2$. It is balanced even conditional on the selector vector $c$. Take median zero, standard deviation $1/2$, $\tau=1/6$ as in the [variance argument][variance], and level $\theta=1/2$.

Give $H$ and all selectors weight one. When all selectors are one, also give the selected bit ($j$ for $H=1$, otherwise $k$) weight one. All remaining weights are zero. Keeping the unit-weight positions fixed preserves the answer, so this is a [fractional certificate][certificate] of size $L=m+2$. At [the actual cutoff][level] the prices are
$$
a_H=a_{c_i}=24L=336,\qquad a_j=a_k=12L/2^m=21/512.
$$
Only a selected data bit can be heavy.

Take the pair whose leading triples are 000 and 111, with both selector vectors all ones. It has positive probability. The hybrid mask set above the level is $A_0\times\{0,1\}^m$ where $A_0=\{000,010,100,101\}$. At 000 and 100 the complementary triple has value zero and puts its heavy weight on the data bit that the high input ignores. The other two triples are each other's complements and both high. Thus the sum of the thresholds $\kappa$ is $2\cdot(1/2)\cdot 2^m=2^m$.

## What cancels

In the [agreement matrix][det], match 000 with 101 and 010 with 100 in both directions and complement the selector mask. Each match agrees on just one data bit. This permutation alone costs only $(21/128)2^m$. A proof that tries to charge the required cost to **every original permutation** fails here.

The signed sum is different. Write $u,v,w$ for the variables of $H,j,k$. Expanding the four-by-four determinant gives
$$
(uvw)^2(u^2-1)(v^2-1)(w^2-1).
$$
The full matrix is its underlying four-by-four matrix tensored with one two-by-two matrix per selector, each having diagonal $t_i$ and off-diagonal one. Each extra determinant has nonzero constant term. By the determinant formula for tensor products the true least cost is $(86037/128)2^m$. The shortfall before cancellation can be arbitrarily severe. With the same construction and the [degree-based allowance][certificate] $L=\pi^2(m+2)^2/2$, the four cheap matches per copy cost $48L/2^m$, tending to zero. This is a valid choice of certificate, with no assumption about which witness a nonconstructive existence proof might choose.

The [formal argument][formal] takes a monomial minimal under divisibility in the **support** of the signed determinant. Multiplying by a polynomial with constant term one preserves this coefficient since no proper divisor occurs. It then counts costs after the simultaneous column operations. This permits precisely the cancellations above. Zero prices and ties are also covered by the [independent test for all costs through dimension four](Cones.md).

[Python](cancellation.py) checks the certificate at all 32,768 inputs, computes the actual prices and thresholds, and expands the 24 signed core terms. Compare [the log](cancellation.log). The tensor calculation and general argument are by hand. The [last step][final] uses that redrawing a uniform bit flips it with probability one half. The mean absolute change on the resulting coordinate doubles under a flip. Squaring this bound and applying Cauchy–Schwarz on that same coordinate gives both printed constants since $1350^2<2^{21}$.

[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/intro.tex#L17-L22
[variance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/variance.tex#L45-L54
[certificate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/certificates.tex#L10-L21
[level]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/variance.tex#L21-L42
[det]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/determinant.tex#L5-L22
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Determinant.lean#L17-L34
[final]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/InfluentialVariable.lean#L75-L95
