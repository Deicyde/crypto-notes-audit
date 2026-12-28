# Note 208 · Which field has to work?

**Both main theorems pass this check.** [Theorem 1.1][paper] and [its Lean statement][poly] require a single field and a single polynomial for the whole Boolean cube. This matters numerically. If a different field may be used on each three-dimensional face, even the claimed level-one bound of 44 for quadratics can fail. That change is a test of the hypothesis. Neither the paper nor Lean makes it.

## An exact test on the truth table

For a fixed Boolean function $f$, take every coordinate face with $d+1$ free bits. On each one form the integer

$$
A=\sum_{u\in\{0,1\}^{d+1}}(-1)^{|u|} f(u,\text{fixed bits}).
$$

Let $g$ be the nonnegative gcd of these sums, with empty gcd zero. The [degree predicate][def] requires the [actual field values zero and one][cube], including in characteristic two.

| Field | When degree at most $d$ is possible |
|---|---|
| Characteristic zero | $g=0$ |
| Characteristic $p>0$ | $p$ divides $g$ |
| Some field | $g\ne1$ |

To see this, replace every positive power of a variable by the variable. This preserves evaluations on the cube and never increases degree. The multilinear interpolant is unique over every field. Indeed, writing a function as its zero slice plus the first bit times the difference of its two slices establishes existence and uniqueness by induction. The coefficient of each monomial is the corresponding alternating sum at the origin, up to sign. It is therefore the image of an integer in the field. A degree-$d$ polynomial has zero alternating sum on every $(d+1)$-face because each monomial misses a free bit. Conversely, all higher alternating sums are differences of these sums, so every coefficient above degree $d$ vanishes. This also explains why extension fields and the Lean universe for the field do not reduce the scope of this Boolean conclusion.

Each sum has magnitude at most $2^d$, since exactly half the signs are positive. For $d\ge1$ it suffices to try the primes up to $2^d$, including 2 when $g=0$. Each of these primes is necessary for this list of characteristics. On just $d+1$ bits, take the indicator of any $p$ even-weight vertices. The only sum is $p$, so exactly characteristic $p$ works. This confirms the [earlier quadratic argument](../../v1-audit/208/README.md) that only 2 and 3 can differ from characteristic zero for $d=2$.

## What breaks if the field can vary by face

For $n=2m+1$, write $t$ for Hamming weight and $M(t)=1_{t>m}$. Define three Boolean functions $f_j$ for $j=0,1,2$ by selecting entry $(t+j)\bmod 3$ of the zero-indexed list $[0,M(t),1]$.

On a face with three free bits and fixed bits of weight $t$, the four successive output values $a,b,c,e$ give $A=a-3b+3c-e$. No three consecutive values are equal. If $b=c$, both outside values must equal $1-b$, so $A=0$. If $b\ne c$, its absolute value is 2, 3 or 4. Thus every such face is quadratic over at least one of $\mathbb F_2,\mathbb F_3$.

The three real signs $1-2f_j$ sum pointwise to $1-2M$. By symmetry each coordinate of the sign of majority has the same Fourier coefficient. Conditioning on the other $2m$ bits shows it is $\binom{2m}{m}/4^m$, since the bit matters exactly on ties. The level-one mass of majority is therefore

$$
(2m+1)\binom{2m}{m}/4^m > 132\qquad(m\ge132^2).
$$

Indeed $4m\binom{2m}{m}^2\ge16^m$ for $m\ge1$ by induction from the central binomial recurrence. By the triangle inequality at least one of the three signs has level-one mass greater than 44. Its level-one term alone makes its noisy norm at $1/44$ exceed one.

For a direct check, the signed sum of first-level coefficients for a symmetric bit profile $f$ converted to a sign is

$$
\frac{n}{4^m}\sum_{t=0}^{2m}\binom{2m}{t}\big(f(t+1)-f(t)\big).
$$

[Lean](Majority.lean#L83-L107) verifies the integer inequality after clearing this denominator. Independently, [Python](check.py) sums $\binom nt(n-2t)(1-2f(t))$ and divides by $2^n$. At $n=34{,}849$ **all three** masses exceed $49.64$ and each global gcd is 1. There is no conflict with Theorem 1.1.

## Even all proper restrictions can mislead

A separate example works for every $d\ge2$ at $n=d+2$. Set the bit to one on five even-weight rows and zero elsewhere. Each column has two ones.

| Initial length | Rows |
|---|---|
| 4 | `0000`, `1010`, `1001`, `0110`, `0101` |
| 5 | `00000`, `11000`, `01100`, `10111`, `00011` |

Prepend pairs of identical columns $[0,1,1,0,0]^T$ to reach the desired length. Fixing any coordinate to zero gives sum 3 and fixing it to one gives $-2$. Thus every proper coordinate restriction has degree at most $d$ over some field, since further restrictions preserve degree. There is no one field that works globally. The full alternating sum is 5, so the minimum degree over all fields is exactly $d+1$, attained in characteristic 5. The full-set Fourier coefficients are $5/2^n$ for the bit and $-10/2^n$ for its sign. This example separates function classes only. The large numerical violations above concern the weaker test on three-dimensional faces.

## Boundary cases and Theorem 1.2

* [Finding 24](../../follow-up/Further-review.md#6-three-further-domain-checks) remains confined to the [radius definition][radius]. For $d=0$ the face test checks edges, so only constants qualify. Every nonnegative radius works. For $d=1$ over $\mathbb F_2$ the signs are signed parities, with norm $\rho^k$ for a parity of $k$ bits, so the admissible radii are exactly $[0,1]$. The single bit rules out larger radii at every positive degree. The [attainment proof][attain] uses $d\ge2$, and the [scalar proof][scalar] uses the explicit radius and the order-one matrix case directly.
* The [paper][paper] and [formal circuit theorem][circuit] both bound the **bit** at positive levels. Theorem 1.1 bounds the **sign**. The [real uniform Fourier convention][fourier] gives $\widehat{1-2f}(S)=-2\widehat f(S)$ for nonempty $S$ and $1-2\mathbb E f$ at the empty set. [Lean divides by two][divide] only at positive levels. The formal Theorem 1.1 additionally includes level zero. This is harmless even at $n=0$, and levels above $n$ are empty.
* The [paper's circuit gates][gates] are covered by [Lean's basis][basis]. MOD tests a nonzero remainder, OR is negated AND on negated inputs, and NOT can use a negated unary AND. After removing dead gates and replacing nullary gates by constants, topological order and longest input paths give [Lean's gate order and levels][order] within the same bounds.
* The [finite law][law] uses the **same prime** for every supported Boolean function, with the error bound at each input. One can select a polynomial for every supported table, or push a polynomial law forward to its tables. Lean [takes error][approx] $1/(4s)$ and a degree bound $D\ge2$ even for constant approximators. Its [version of Proposition 6.3][prob] accepts $s\ge n$ as an upper bound on the number of bits. This covers $n=0,1$ as well. As in the [paper's final conversion][pcproof], the [last estimate][finish] uses $39\le(25/4)^2$ and $h,k\ge1$ to recover exactly $(25p^2\log_2 s)^{2hk}$. No alternative constant is needed.

## What was verified

[Faces.lean](Faces.lean) proves the integer face criterion, magnitude bound, large-characteristic reduction and sign conversion on a recursively represented cube. [Witness.lean](Witness.lean) and [Test.lean](Test.lean) verify the five-row family for all lengths from four onward. [Central.lean](Central.lean) and [Majority.lean](Majority.lean) prove the binomial bound, local divisibility tests and the strict signed-sum violation for some shift at every stated $m$. [The exhaustive scan](expected-python.log) compares face gcds with independently interpolated coefficients and checks both Fourier conventions for all truth tables on zero through four bits. It finds 672 four-bit tables whose three-dimensional faces each pass but which fail globally for $d=2$.

The field interpretation of integer divisibility, the gcd argument, the passage from symmetric functions to binomial sums and the source comparison are written arguments. These independent Std files do not import or rebuild the upstream Mathlib proofs or certify the earlier audit's improved constants.

With Lean 4.34.1 available through Elan and Python 3.10 or later, run from this directory.

~~~sh
sh replay.sh > replay.log
cmp replay.log expected.log
~~~

The script checks 42 axiom reports, rejects placeholders and warnings, and compares the Lean and Python runs with [expected.log](expected.log) and [expected-python.log](expected-python.log).

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/tex/intro.tex#L15-L38
[poly]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Statements.lean#L12-L16
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Definitions.lean#L32-L47
[cube]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/MvPolynomial/Defs.lean#L14-L26
[radius]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Definitions.lean#L59-L62
[attain]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Polynomials/Radius.lean#L49-L76
[scalar]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Polynomials.lean#L14-L49
[circuit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Statements.lean#L45-L48
[fourier]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Fourier/Definitions.lean#L22-L46
[divide]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Polynomials/BooleanFunctions.lean#L51-L66
[gates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/tex/circuits.tex#L3-L9
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L94-L123
[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L17-L59
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/ProbPolynomial.lean#L17-L24
[approx]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Circuits.lean#L28-L45
[prob]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Circuits/ProbabilisticPolynomials.lean#L56-L67
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Circuits.lean#L49-L81
[pcproof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/tex/circuits.tex#L23-L38
