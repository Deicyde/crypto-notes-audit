# Note 149 · Does the two-part matching step lose a factor?

**Result.** The reduction used in [Theorem 6.1(b)][main] and [both versions of 7.1(b)][degree] survives a sharp test. A single allowed AND gate makes the quadratic term consume the full squared denominator in [Step 4][step4]. The basis used in the proof leaves exactly one factor of $\varpi$ in the error matrix on the entries below. That is sufficient for the proof. No main-theorem defect found.

## An allowed input to the matching lemma

Use $a=\varpi=2^{1/D}$, $\kappa=Dw$, $c=a^{\kappa+1}$ and $s=2\kappa+1-D$. Take two parts of $L$ blocks each. The [formal choice of lengths][length] gives $L=50(Dw)^2$ for [ordinary or split inner product][ip] and $L=100\cdot 2^D(Dw)^2$ for [generalized inner product][gip]. With $m=2L$ the [partition][partition] has exactly two parts. Ordinary inner product uses $D=1$. Write $F=2^r$ for the number of labels on an $r$-bit block.

In each of the first $s$ blocks write the block monomial as $x_iY_i$, where $x_i$ has weight one. Here $Y_i=y_i$ in the split case and $Y_i$ is the product of the other $D$ bits in the generalized case. Partition these blocks into $w$ nonempty groups, possible since $w\le s\le L$. Take one AND of the $w$ allowed tests $\bigoplus_{i\in g}Y_i$. Its exact indicator $P$ has degree at most $w$ in those tests and

$$
p=a^\kappa P=2^wP=\prod_g\left(1-\prod_{i\in g}(1-2Y_i)\right)\in\Lambda.
$$

This tests the [universal matching implication][general] on an exact circuit polynomial. It does not assume the randomized approximation procedure selects this polynomial.

## The coefficient that could spoil the reduction

Use the [adapted block basis][basis]. The mirror exchanges $+$ and $-$ and fixes other labels. Write $\delta$ for the excess of plus over minus. For each representative $\tau$ with $\delta\ge 0$ split $u_\tau=e_\tau+e'_\tau$ by the two values of the part function $f_i$. Then $u_{\bar\tau}=a^\delta(e_\tau-e'_\tau)$. The [switch][orient] sends $e_\tau$ to $e'_\tau$ and kills the side $f_i=1$. Its ambiguity $f_i-d_i$ vanishes on representatives and sends $u_{\bar\tau}$ to $-2a^\delta e'_\tau$. Hence the [actual lattice generators][lattice] give the basis

$$
e_\tau,\qquad e''_\tau=a^{-\max(0,2\kappa+2-D-\delta)}e'_\tau
$$

with zero vectors omitted. Indeed the two side-one generators are $e'_\tau$ and $-a^{D+\delta}e'_\tau/c^2$, and different mirror orbits are independent. **At $\delta=s$ this gives $e''=e'/a$.**

Let $A=\{x\}$, so $u_A=a(1-x)$. On the $L-s$ inactive blocks of part one, take one zero-excess label $\gamma$ per mirror orbit, choosing its orientation so $\eta=(A^s,\gamma)$ is a representative. Take $\tau=(+^s,\bar\gamma)$. In $p u_\eta$ the coefficient of $u_{\bar\tau}$ is exactly $\beta=(-1)^{w+s}$. Each group must supply its character term, since omitting it leaves an active $u_A$ with no minus component. In each active block the coefficient of $u_-=a(1-2xY)$ in $a(1-x)(1-2Y)$ is $-1$ by the coefficient of $xY$. The inactive labels are unchanged, so cross entries between distinct choices of $\gamma$ vanish. The unit coefficient also certifies that the denominator exponent $\kappa$ cannot be lowered for this $P$.

Now $[d_1,p]e_\eta=(d_1-f_1)(p u_\eta)$. Its $e'_\tau$ coefficient is $2a^s\beta=a^{2\kappa+1}\beta$. Thus its $e''_\tau$ coefficient is **exactly $c^2\beta$**, attaining the [commutator divisibility][comm].

For [two parts][two], $d=d_1\otimes 1+J_1\otimes d_2$, with $J_i=(-1)^{f_i}$. Because $p$ acts only on part one and $d_1 p d_1=0$, expansion gives $dpd=-J_1[d_1,p]\otimes d_2$. Choose any second-part representative $\nu$ with $\delta(\nu)>2\kappa$, so $d_2 e_\nu=e'_\nu=e''_\nu$. Between columns $e_\eta\otimes e_\nu$ and rows $e''_\tau\otimes e'_\nu$ the sign $J_1$ on the output is $-1$. Consequently $dpd$ has submatrix $c^2\beta I$. Only this quadratic term can move both sides at once. With $G=1+d/c$, $f=f_1\oplus f_2$ and $J=J_1J_2$, the [conjugation formulas][conj] give the respective submatrices

$$
GpG^{-1}=p+[d,p]/c-dpd/c^2\quad\longmapsto\quad -\beta I,
$$

$$
cG(f-P)G^{-1}=Jd+cf-aGpG^{-1}\quad\longmapsto\quad a\beta I.
$$

The mixed term really survives in the first matrix. In the second it vanishes modulo $a$, just as required. Reading the row in unscaled $e'_\tau$ coordinates would instead give $\beta I$ there, which explains why using the lattice from the proof matters. Lean's extra left multiplication by $J$ has sign $+1$ on the selected rows.

**Independent check on this circuit.** Conditional on all $Y_i$, the target is uniform whenever some $Y_i=1$, since the corresponding $x_i$ is still a fair bit. Otherwise the gate and target both give zero. Its exact advantage is therefore $2^{-m-1}$ in the pair case and $(1-2^{-D})^m/2$ in the generalized case. At the stated lengths both are below $1/4$, the second term of bound (b). This checks the chosen circuit directly. The universal argument still needs the matching step for other polynomials.

## Size and reproduction

At least $F^{L-s}/(2(L-s)+1)$ inactive labels have zero excess. The central coefficient of $(z+F-2+z^{-1})^{L-s}$ is maximal by symmetric unimodality, preserved at each multiplication by summing a three-term moving window and $F-3$ copies of the old sequence. Taking mirror orbits costs at most a factor two. By [the walk estimate][length] and symmetry, at least $F^L/4$ second-part labels have $\delta>2\kappa$. Thus the displayed diagonal submatrix has size at least $F^{2L-s}/(8(2(L-s)+1))$. For $D=1,\ell=3,h=1$ this gives $w=90$, $m=810000$, a nontrivial advantage bound of $3/8$ and more than $2^{1619617}$ diagonal entries. This counts entries in a specific minor, and makes no claim about optimality of the final advantage bound.

Run `python3 precision.py`. The [script](precision.py) independently converts complete first-part truth tables to adapted coordinates at $D=1$, $w=1,2,3$, using reduced lengths $L=2w+2$. It checks all 25 first-part entries at each length, enumerates the second-part choices, checks agreement on the reduced first part, tests the local full monomial for widths 2 through 9 and verifies the large-instance arithmetic. The [transcript](precision.log) records these finite checks. The general argument above is by hand. No full tensor matrix was enumerated and no new Lean proof was compiled.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/tex/proof-main.tex#L5-L13
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/tex/proof-degree.tex#L5-L17
[step4]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/tex/proof-main.tex#L61-L73
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Weights.lean#L122-L139
[ip]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/ExplicitBounds.lean#L54-L75
[gip]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/ExplicitBounds.lean#L19-L31
[partition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Matching.lean#L60-L72
[general]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/tex/proof-degree.tex#L21-L42
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Blocks.lean#L67-L82
[orient]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Matching/OnePart.lean#L67-L109
[lattice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Matching/OnePart.lean#L128-L135
[comm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Matching/OnePart.lean#L176-L188
[two]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Matching/TwoParts.lean#L120-L133
[conj]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Matching/Switch.lean#L92-L133
