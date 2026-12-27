# Note 207 · When does the best correlation actually jump?

**[Theorem 1.1][intro] survives [finding 68][prior].** The [overview][overview] compresses a multi-bit remainder into the description of one polynomial. The theorem needs just one bit. Its claim about the jump at a power of two is quantitative. At some input lengths the optimum stays flat. At others the increase is positive but exponentially small. The calculations below concern the optimum over **all** polynomials.

## What enters the proof

Let $C_d(n)$ be the best [absolute correlation][defs] at degree at most $d$ over $\mathbb F_2$, with $\omega=e^{2\pi i/3}$. The expectation is over all $2^n$ inputs. [Conditional probabilities within residue classes][denominator] have different denominators. The candidate set is finite and contains the constants.

For each power of two $D\ge2$, put $B_D=\cos(\pi/(3D))$. The [formal statement][statement] bounds every degree below $D$ by $B_D^n$. It promises a symmetric witness of degree at most $D/2$ with correlation at least $(2/\pi)B_D^n$.

* The [upper argument][upper] first pays a factor $\pi D/2$ in Lean, where the [paper][waves] pays $D^2$. Adding $k$ copies on disjoint input sets preserves the degree bound and raises correlation to its $k$th power. Either factor disappears since it is independent of $k$. No symmetry assumption enters.
* The [lower construction][lower] outputs the digit worth $D/2$ of $s-j|x|$, with $j$ nearest to $D/3$. The [digit lemma][digit] covers signed integer coefficients. Since $3j=D\pm1$, the [frequency mismatch][third] is $1/(3D)$. Factoring through the remainder requires no decoding of the other bits. For $n=0$ all correlations are one.

## The sharp exponential coefficient

[Lean's jump bound][jump] has prefactor $2/\pi$ and exponent $n/(4D^2)$. Apply Theorem 1.1 at both $D$ and $2D$. For $x=\pi/(6D)$,

$$
\frac2\pi \left(\frac{\cos x}{\cos 2x}\right)^n
\le\frac{C_D(n)}{C_{D-1}(n)}
\le\frac\pi2 \left(\frac{\cos x}{\cos 2x}\right)^n.
$$

The logarithm of the cosine ratio is $\int_x^{2x}\tan t\,dt>3x^2/2=\pi^2/(24D^2)$. Thus **$\pi^2/24$ can replace $1/4$**. No larger coefficient works uniformly with any fixed positive prefactor. For fixed $D$ let $n$ tend to infinity in the upper bound, then let $D$ grow through powers of two and use $\tan t/t\to1$. In particular $n\ge1.1D^2$ suffices for a strict increase, since $\exp(11\pi^2/240)>\pi/2$.

## The first input length with a strict increase

For each fixed power of two $D\ge4$, the first such $n$ is **$D+1$**, where

$$
0<C_D(n)-C_{D-1}(n)<2^{1-n}.
$$

Here is a direct count. For $n\ge2$ write $e=(-1)^n$, $m=(2^n-e)/3$ and $t=-n\bmod3$. The three residue class sizes, starting with $t$, are $(m+e,m,m)$ by the binomial theorem and $(1+\omega)^n$. In particular $m$ is odd. If $a,b,c$ are the sums of the signs in these classes, the correlation squared times $4^n$ equals

$$
H(a,b,c)=a^2+b^2+c^2-ab-bc-ca.
$$

Unrestricted maxima occur at box corners by strict convexity in each coordinate. For positive magnitudes, the largest should have sign opposite to the other two, as direct substitution shows. If $n$ is even the unique winning class up to complement is $t$. Its indicator has degree exactly $n-1$. The top multilinear coefficient is the parity of its size, hence zero. Indeed summing a multilinear polynomial over the cube modulo two cancels every monomial missing a variable. Restricting any one bit to zero gives an odd count, since the exceptional class in dimension $n-1$ is $t+1$.

For odd $n\ge5$ the two unrestricted winning classes each have odd size, excluding them at degree $n-1$. The class $t$ is feasible with score $(2m-1)^2$. Any table with mixed signs in a class loses at least two from that coordinate's allowed magnitude. Maximizing over the resulting smaller box gives the following bounds.

| Mixed class | Corner magnitudes | Largest $H$ |
|---|---|---|
| $t$ | $m-3,m,m$ | $4m^2-6m+9$ |
| Either other | $m-1,m-2,m$ | $4m^2-6m+3$ |

Both fall strictly below $(2m-1)^2$ since $m\ge11$. Thus only the indicator of $t$ and its complement win at degree $n-1$, and both have that exact degree.

For $n<D$ all functions already have degree at most $D-1$. For $n=D$ the even case applies. For $n=D+1$ the odd case proves strictness. To bound its size, take the unrestricted winning residue $r$ with $n+r\equiv2\bmod3$ and flip the answer at the all-zero input. This makes both the full count and every count on a face with one coordinate fixed to zero even. Thus all coefficients of degrees $n,n-1$ vanish. Changing one input costs at most $2/2^n$ in correlation, and the unrestricted optimum strictly exceeds $C_{n-1}(n)$.

[Exact checker](boundary.py) · [Output](boundary.log). Run `python3 boundary.py`. The checker counts all degree-at-most-$n-1$ tables through nine bits. Through five bits it also enforces degree at most $n-2$ by tracking parity and the bitwise XOR of the selected inputs. At $n=5$ the squared optimum rises from $381/1024$ to $441/1024$ at degree four. At $n=3$ degrees one and two tie at $27/64$, explaining the exclusion of $D=2$ from the first-length formula.

These written deductions do not settle every intermediate length or the [general symmetry question][open]. No new Lean build was run.

[prior]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/findings-66-68/Residues.md#L3-L7
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/intro.tex#L13-L21
[overview]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/README.md#L11-L13
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Definitions.lean#L40-L53
[denominator]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/findings-66-68/Residues.md#L9-L32
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Statements.lean#L24-L47
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/EveryFrequency.lean#L75-L123
[waves]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/waves.tex#L41-L58
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/EveryFrequency.lean#L125-L145
[digit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Digit/Degree.lean#L88-L96
[third]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/Three.lean#L17-L55
[jump]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/Three.lean#L75-L96
[open]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/open.tex#L3
