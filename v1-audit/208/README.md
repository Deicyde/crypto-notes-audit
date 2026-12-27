# Note 208 · Testing the constant in the polynomial Fourier bound

**[Theorem 1.1][intro] survives [finding 24][prior].** Its degree assumption is explicit on both sides. In fact, the argument below replaces **11 by 8.32** for Boolean functions over every field. For $F=(-1)^f$ and $d\ge2$ it gives

$$
\|F\|_{1/(8.32d^2)}\le1,\qquad
\sum_{|S|=k}|\widehat F(S)|\le(8.32d^2)^k.
$$

This is a written deduction from the pinned lemmas plus a separate quadratic argument. The [formal theorem][statement] uses 11. No optimality claim is intended.

## What the hypotheses exclude

The [unfolded theorem][unfolded] evaluates a polynomial of total degree at most $d$ on every Boolean input, requires literal field values 0 and 1, and then takes real signs and divides the Fourier sums by $2^n$. This matters in characteristic two, where forming the signs in the field would lose the distinction. The bound includes $n=0$ and level zero. Levels above $n$ are empty.

* The [radius definition][definitions] uses an unrestricted real supremum. For degree zero every nonnegative radius works. Restricting the definition to $[0,1]$ gives radius one there and changes nothing for positive degree, since a single input bit forces $\rho\le1$. The [attainment argument][radius] proves boundedness and closure for the degrees used. The [scalar proof][scalar] does not depend on that supremum.
* The [matrix theorem][matrix] uses $F_P=\operatorname{rank}(P)/R$ and only requires idempotence at Boolean points. The [paper's complement identity][complement] needs positive matrix order. With Lean's division convention the empty matrix has $F_P=F_{I-P}=0$, so $F_{I-P}=1-F_P$ fails. Lean [handles zero separately][rank] and the inequality reads $0\le0$. The scalar call uses $R=1$.

## How far the matrix proof goes

The [last projection argument][projection] fixes $d\vartheta=1$. Revisit its proof with $t=d\vartheta=1047/1000$, so $3t=3.141<\pi$. The [stability parameters][params] still satisfy $0<\vartheta<\pi/5$ for every $d\ge2$, and [existence][exist] holds throughout that interval.

Write $\psi$ for the cube's phase. Set $\gamma=\psi-t/2$ and $\alpha=\gamma-\pi/2$. The [image lemma][image] requires $\alpha<\psi-2t$ and $\psi+t\le\alpha+\pi$. These reduce to $3t<\pi$ and $3t\le\pi$. Substituting $t=\pi/3$ directly would break the strict inequality.

The image $J$ has phases in $[\gamma-t/2,\gamma+t/2]$. Its quotient in the original cube sum $M$ lies in the same heart, so [projection along $\gamma$][sector] gives

$$
m(J)\cos(t/2)\le \operatorname{Re} Z_\gamma(J)
\le \operatorname{Re} Z_\gamma(M)=R(2c)^n\cos(t/2).
$$

Cancel the positive cosine. By the [mass bound][mass] with [its exact rate][rate], and the same complementary projection argument, Theorem 5.1 holds at

$$
r=(\sec x-1)\cos(3x),\qquad x=t/(2d),\quad c=\cos x .
$$

For $d=2,3$ use $\cos x\le1-x^2/2+x^4/24$ and $\cos y\ge1-y^2/2+y^4/24-y^6/720$ at $y=3x$. Exact arithmetic gives $d^2r>100/1003$ and $d^2r>25/208$, respectively. For $d\ge4$, the same upper bound on $\cos x$ gives $\sec x-1\ge x^2/2$, hence

$$
d^2 r\ge(t^2/8)(1-(3t/8)^2/2)>1/8.
$$

This gives the constant 10.03 for matrices in every degree and 8.32 from degree three onward. The remaining step is specific to Boolean functions.

## Quadratics over every field

Multilinearize on the cube. The coefficients are alternating sums of Boolean values, so they lie in the prime field. We prove $\|F\|_{1/25}\le1$, which suffices since $1/25>1/(8.32\cdot4)$.

**Characteristic two.** Write $f=Q$ over $\mathbb F_2$. Let $B(x,h)=Q(x+h)+Q(x)+Q(h)+Q(0)$, a bilinear form of rank $s$ with radical $H$. Squaring a Fourier coefficient and averaging first over $x$ gives

$$
|\widehat F(u)|^2=2^{-n}\sum_{h\in H}(-1)^{Q(h)+Q(0)+u\cdot h}.
$$

The exponent restricts to a linear form on $H$. Thus the nonzero spectrum is an affine space of dimension $s$ with magnitudes $2^{-s/2}$. Project bijectively onto $s$ independent coordinates. Projection cannot increase Hamming weight, so $\|F\|_r\le 2^{-s/2}(1+r)^s$ for $0\le r\le1$, sufficient at $1/25$.

**Other characteristics.** Work over $\mathbb F_3$. This also covers characteristic zero and primes at least five. Every third mixed difference on a Boolean three-face is an integer between $-4$ and $4$. If it vanishes in any such field it vanishes integrally, hence modulo three. These differences detect all multilinear coefficients of degree above two by further differencing. A direct lift from characteristic three to the reals would fail, for example on the indicator of Hamming weight one on three bits, whose third difference is 3.

If there is a mixed term, write $f=a(z)+b(z)x+c(z)y+Dxy$ with $D\ne0$ and $b,c$ affine. Comparing the $xy$ coefficient of $f^2=f$ after reducing $x^2=x,y^2=y$ gives

$$
2Da+2bc+2D(b+c)+D^2=D.
$$

Thus $a$ is determined by $b,c$. For fixed $x,y$, the sign is a function of two affine forms on $z$. In the affine case one form suffices. Extend this sign arbitrarily to unused points of $\mathbb F_3^2$. Parseval and Cauchy–Schwarz give Fourier coefficient sum in absolute value at most 3 on that group. Each character pulled back to the bits has norm at most one at radius $1/2$. Indeed it factors over bits, each nonconstant factor contributing $1/2+\sqrt3/4$. Summing over the four settings of $x,y$ costs $(1+1/2)^2$, since their indicator functions each have norm $(1+1/2)^2/4$. Hence $\|F\|_{1/2}\le27/4$.

For nonconstant $f$, each output occurs on at least a quarter of the cube. Fix all variables outside a highest-degree monomial. Its coefficient survives every such fixing, so both outputs occur among at most four settings. Thus $|\mathbb E F|\le1/2$. Convexity of the noisy norm in the nonnegative radius yields

$$
\|F\|_{1/25}\le (23/25)(1/2)+(2/25)(27/4)=1.
$$

Constants give equality directly. [Monotonicity][mono] and [extraction of one level][level] finish the stated bounds. The [random parity equivalence][parity] also applies at the improved radius.

## A separate check on Theorem 1.2

The [circuit theorem][circuits] can use **10 in place of 25** even with the original polynomial estimate. The [shared approximation lemma][smolensky] gives error $s/p^m$ for any positive integer $m$. Put $L=\log_2 s$ and choose $m=\lceil\log_p(4s^2)\rceil$. This retains error at most $1/(4s)$ and gives degree bound $D=((p-1)m)^h\ge2$.

In fact $(p-1)m\le(8/5)pL$. For $p=2$ check $s=4,5$ directly, then use $m\le2L+3$ and $L\ge5/2$ for $s\ge6$. For larger primes divide by $pL$ and bound the ratio by

$$
(1-1/p)(3/\log_2 p+1/2).
$$

For $p=3,5$ use $\log_2 p>30/19,9/4$ respectively. For $p\ge7$ use $\log_2 p>11/4$ and discard the prefactor. Each bound is at most $8/5$.

[Proposition 6.3][prob] with $s$ as the upper bound on the number of inputs gives $3(26p^2D^2)^k$ for the sign. Returning to the Boolean output [divides positive levels by two][transfer]. The result is at most $(39p^2 D^2)^k\le (10p^2L)^{2hk}$, since $39p^2\le(39p^2)^h$, $39(8/5)^2<100$ and $h,k\ge1$.

[Exact checker](margins.py) · [Recorded output](margins.log). Run `python3 margins.py`. It verifies rational margins and checks every nonconstant Boolean function on one through four bits for the quadratic cases. On four bits, 112 functions have degree at most two modulo three and higher degree over the reals. The checks do not formalize the new argument or rebuild Lean. The written bounds above address the polynomial and circuit inequalities only.

[prior]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/follow-up/Further-review.md#L105
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/tex/intro.tex#L15-L30
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Statements.lean#L12-L41
[unfolded]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Examples.lean#L18-L30
[definitions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Definitions.lean#L44-L62
[radius]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Polynomials/Radius.lean#L55-L76
[scalar]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Polynomials.lean#L14-L49
[matrix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/tex/mass.tex#L3-L10
[complement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/tex/mass.tex#L77-L85
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Mass/Conclusion.lean#L119-L136
[projection]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Mass/Conclusion.lean#L52-L74
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Modules/Charge.lean#L66-L73
[exist]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Existence.lean#L47-L55
[image]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Mass/Projections.lean#L45-L53
[sector]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Triangulated/Stability.lean#L131-L148
[mass]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Mass/Norm.lean#L105-L112
[rate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Mass/Norm.lean#L18-L31
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/NoisyNorm.lean#L17-L18
[level]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/NoisyNorm.lean#L62-L63
[parity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Polynomials/Noise.lean#L66-L78
[circuits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Statements.lean#L45-L48
[smolensky]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Boolean/Smolensky.lean#L120-L128
[prob]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Circuits/ProbabilisticPolynomials.lean#L56-L61
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Circuits.lean#L49-L68
