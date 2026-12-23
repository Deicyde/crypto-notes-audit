# Note 207 · What one bit captures, and when the distinction costs a constant

**Follow-up to finding #68.** The [overview](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/README.md#L11-L19) describes a single polynomial computing a remainder. The proofs use one Boolean *function* of the remainder. I found no step that decodes a full remainder from one bit. [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Statements.lean#L24-L31) survives this check.

There is a separate numerical distinction. Counting the fraction of **all inputs** that both have a given remainder and produce 1 gives the formal theorem. Counting the fraction **within each remainder class** that produce 1 gives a different bound. Reusing the theorem's constant for the second reading fails on three bits and on infinitely many larger cubes.

I also determined which symmetric polynomials attain the [million-bit example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Statements.lean#L54-L57). Among symmetric Boolean functions with degree at most $d$ over $\mathbb F_2$, the same four win for every $16\le d\le31$. All four have degree 16. A [direct binomial count](Winners.md) independently verifies the winners. The proof below leaves the [open comparison with nonsymmetric polynomials](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/open.tex#L3) unresolved. These calculations are independent deductions from the cited definitions and results.

## The denominator changes the answer

Let $D\ge 2$ be a power of two and let $P$ be a polynomial over $\mathbb F_2$ of degree below $D$. Let $W$ be the number of ones in a uniform $n$-bit string. Write $R=W\bmod 3$, $\omega=\exp(2\pi i/3)$ and

$$
p_r=\Pr(R=r),\qquad u_r=\Pr(P=1,R=r),\qquad q_r=\Pr(P=1\mid R=r).
$$

Use $q_r$ only when $p_r>0$. The [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Statements.lean#L65-L70) bounds $|u_r-u_s|$ by $(4/3)B^n$ for $B=\cos(\pi/(3D))$. The [informal explanation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/intro.tex#L8-L9) can also be read as a statement about $q_r$. The qualitative interpretation works, with a correction for the unequal class sizes. The same numerical constant fails.

Take $D=2$, $P=W\bmod 2$, $n=3$. Parity has degree one.

| Remainder | Class size | Inputs with output 1 | Joint fraction | Conditional fraction |
|---|---:|---:|---:|---:|
| 0 | 2 | 1 | 1/8 | 1/2 |
| 1 | 3 | 3 | 3/8 | 1 |
| 2 | 3 | 0 | 0 | 0 |

The last two rows differ by $3/8$ jointly and by $1$ conditionally. The formal right side is $\sqrt3/2$.

For every $n=6k+3$, set $Z=\mathbb E[(-1)^P\omega^W]$, $Z_0=\mathbb E[\omega^W]$, $\rho=|Z|$ and $\epsilon=2^{-n}$. For parity, $Z=((1-\omega)/2)^n$ is purely imaginary with $\rho=(\sqrt3/2)^n=B^n$, while $Z_0=((1+\omega)/2)^n=-\epsilon$. Consequently $p_1=p_2=(1+\epsilon)/3$ and

$$
|u_1-u_2|=\rho/\sqrt3,\qquad
|q_1-q_2|=\frac{\sqrt3}{1+\epsilon}\rho>\frac43 B^n.
$$

The conditional leading constant must therefore be at least $\sqrt3$ in a bound uniform in $D$ as $n$ grows.

### A quantitative replacement

For any Boolean output, put $a_r=p_r-2u_r$. The three-point Fourier identities give

$$
3p_r=1+2\Re(\omega^{-r}Z_0),\qquad
3(a_r-a_s)=2\Re((\omega^{-r}-\omega^{-s})Z).
$$

Since distinct cube roots are $\sqrt3$ apart, the joint estimate sharpens to $|u_r-u_s|\le(\rho+\epsilon)/\sqrt3$. For $n\ge2$ every class has positive mass and

$$
2p_r(q_r-q_s)=a_s-a_r+(p_r-p_s)(1-2q_s).
$$

Writing $\Delta=\max q_r-\min q_r$ gives

$$
\rho-\epsilon\ \le\ \Delta\ \le\
\frac{\sqrt3(\rho+\epsilon)}{1-2\epsilon}.
$$

The upper estimate uses $3p_r\ge1-2\epsilon$. For the lower estimate, subtract the midpoint $c=(\max q_r+\min q_r)/2$ inside $Z=(1-2c)Z_0-2\sum_r p_r(q_r-c)\omega^r$ and use the triangle inequality. With $\rho\le B^n$ the leading conditional constant $\sqrt3$ is sharp since $\epsilon/B^n\le3^{-n/2}$. The [upstream joint proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/Three.lean#L166-L192) and [class-size calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Sanity.lean#L85-L100) are consistent with these identities.

## Which degree does each construction actually use?

[CountsModulo](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Definitions.lean#L40-L49) means $P(x)=f(W\bmod Q)$. For $Q=p^a$ over $\mathbb F_p$, this describes **exactly** the symmetric cube functions of degree below $Q$. The [upstream lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Digit/Degree.lean#L56-L65) supplies one direction.

For the converse, the unique multilinear expansion of a symmetric function has one coefficient $c_j$ for all monomials of size $j$. It evaluates to $\sum_{j=0}^n c_j\binom Wj$. For $j<Q$, this binomial coefficient modulo $p$ only depends on $W\bmod Q$, since $(1+z)^Q=1+z^Q$ in the field. This also explains why the [binary digit result](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/digit.tex#L3-L5) gives a collection of output bits when the entire remainder is wanted.

Here and below, degree zero includes the zero function. When $n\ge Q-1$ all residues occur. For a nonzero residue table let $F(z)=\sum_{w=0}^{Q-1} f(w)z^w$. Its exact degree as a cube function is

$$
Q-1-\operatorname{ord}_{z=1}F(z).
$$

Indeed $\sum_{w=0}^{Q-1}\binom wj z^w=z^j(1-z)^{Q-1-j}$ in $\mathbb F_p[z]$ for $0\le j<Q$. This follows by multiplying the binomial generating series by $1-z^Q=(1-z)^Q$ and retaining the first $Q$ coefficients. The term with largest $j$ and nonzero $c_j$ has uniquely smallest order at 1. In particular any single-residue indicator has degree exactly $Q-1$.

For a set of $h>0$ residues in an arithmetic progression with step $b$ coprime to $p$, its indicator has degree $Q-\gcd(Q,h)$, provided $h\le Q$. Reduce $z^a(1-z^{bh})/(1-z^b)$ modulo $z^Q-1$, taking the initial residue $a$ and step $b$ positive or zero as appropriate, with $b>0$. Its order at 1 is $p^{v_p(h)}-1<Q$, unchanged by reduction. For $h=0$, the same degree convention gives zero.

### Direct uses in the proofs

* **The main lower bound.** The [rounding argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/EveryFrequency.lean#L125-L145) uses the digit worth $D/2$ of $s-kW$, where $k$ is the nearest integer to $D/3$ for this application. Since $3k=D\pm1$, $k$ is odd. Shifting $W$ by $D/2$ flips that output. Subtracting the ordinary digit worth $D/2$ leaves a function of $W\bmod(D/2)$, of degree below $D/2$. Thus the constructed polynomial has degree exactly $D/2$ when $n\ge D/2$. The [upper bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/EveryFrequency.lean#L106-L123) uses independent copies of an arbitrary polynomial and never decodes a residue.
* **The first missing digit.** The [stripe construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Digit/OneDigit.lean#L74-L84) used in [Theorem 2.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Digit/OneDigit.lean#L152-L159) subtracts the digits worth $D$ at $W$ and $W-m$, where $m=\lfloor(n+2-D)/2\rfloor$. For $n\ge D-1$ the result on residues is the indicator of the first $m\bmod D$ residues, possibly complemented. Its degree is $D-\gcd(D,m)$. For $n<D-1$, both arguments stay in $[0,D-1]$ on the cube and the output is zero.
* **The high-degree mod-3 guess.** The [actual predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/Three.lean#L194-L210) selects residues of nonnegative weights $w$ with $|n-2w|<D$ and $w\equiv r\pmod3$. The strict inequality excludes both tied endpoints. For $n\ge D-1$ the selected weights form a progression of step 3 with distinct residues. If there are $h$ such weights the degree is $D-\gcd(D,h)$. For $n<D-1$ it computes the target indicator exactly on the cube. Its degree is $\max(0,n-\mathbf1_{n+r\equiv0\bmod3})$. Indeed the coefficient at size $j\ge1$ is $\sum_{i\equiv r\bmod3}\binom ji\bmod2$. Pascal's recurrence cycles the three coefficients through $(1,1,0),(1,0,1),(0,1,1)$ starting at $j=1$.
* **Parity checks at modulus two.** The [sanity check](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Sanity.lean#L151-L154) uses the ordinary parity bit. The [one-remainder argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/OneRemainder.lean#L126-L138) separates the constant and nonconstant Boolean tables on two residues. Their degrees are zero and one, respectively, for positive input length.
* **Odd prime powers.** The [parity majority](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Blocks/OddPrimes.lean#L121-L136) in [Proposition 5.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Blocks/OddPrimes.lean#L156-L163) chooses 1 precisely when odd weights outnumber even weights in a class modulo $Q=p^a$, with $p$ odd and $a\ge1$. Its degree over $\mathbb F_p$ is exactly $\min(n,Q-1)$, as proved next.

### Why the odd-prime construction uses the full available degree

For $n<Q-1$ each reachable weight is alone in its class and the output is parity. The expression $(1-\prod_i(1-2x_i))/2$ has degree $n$ in odd characteristic.

For $n\ge Q-1$, the two parities within a class modulo $Q$ correspond to weights separated by $Q$ modulo $2Q$. Consider the simple walk $2W-n$ modulo $4Q$. Write $H_n(d)$ for the number of strings reaching a specified vertex at distance $d$ from zero. Reflection equates the counts at the two vertices of a given distance. For $0\le d\le2Q-2$ of parity $n$, $H_n(d)\ge H_n(d+2)$ with strict inequality when $d\le n$.

To see this, start with the point mass at zero. The next difference at $d$ is $H_n(d-1)-H_n(d+3)$, reflecting arguments through 0 or $2Q$ when necessary. In the interior this is a sum of two consecutive differences. At $d=0$ it is $H_n(1)-H_n(3)$, strict whenever this comparison occurs since $n$ is odd. At $d=2Q-2$ it is $H_n(2Q-3)-H_n(2Q-1)$. These give the stated induction, including the boundary of the reachable interval.

The paired vertices are antipodal. Unless both distances are $Q$, the closer vertex has distance at most $Q-1\le n$ and wins strictly. Hence the upstream rule chooses precisely the residues of odd weights in $|2w-n|<Q$. A tie gives zero. For even $n$ the interval contains $Q$ integers, with $(Q\pm1)/2$ odd. For odd $n$ it contains $Q-1$ integers, exactly $(Q-1)/2$ odd. None of these counts is divisible by $p$, so $F(1)\ne0$ and the degree is $Q-1$.

## Which symmetric functions actually win?

Let $D\ge2$ be a power of two. Put $B=\cos(\pi/(3D))$, $C=\cos(2\pi/(3D))$, $A=2/(D\sin(\pi/D))$ and $k$ equal to the nearest integer to $D/3$. Define $D$ sign tables

$$
f_s(w)=
\begin{cases}
+1 & (s-kw)\bmod D<D/2,\\
-1 & \text{otherwise},
\end{cases}
\qquad 0\le s<D.
$$

**Claim.** If $n\ge2D^2\log D$ with natural logarithm, every maximizer of correlation among symmetric polynomials of degree $<D$ has sign table $f_s$ for some $s$. Thus the symmetric optimum is exactly constant across all degrees allowed from $D/2$ through $D-1$. Writing $M$ for this optimum,

$$
A\le \frac M{B^n}\le A+(D-1)\exp(-n\pi^2/(6D^2)).
$$

The [paper's averaging calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/waves.tex#L56-L58) supplies the lower bound. The new step here is exclusion of every other sign table. The size assumption matters. At $D=4,n=3$ the best symmetric squared correlation is $27/64$ for degree at most two and $31/64$ for degree at most three. The latter is achieved by the indicator of weight one.

### Isolating the leading mode

Write $e(t)=\exp(2\pi i t)$ and $a_j=D^{-1}\sum_{w=0}^{D-1} f(w)e(jw/D)$ for any sign table. Fourier inversion and the binomial theorem give correlation

$$
\left|\sum_{j=0}^{D-1}
a_j e\left(\frac n2(1/3-j/D)\right)
\cos^n\left(\pi(1/3-j/D)\right)\right|.
$$

Mode $k$ has cosine $B$. Every other mode has absolute cosine at most $C$, since its distance to $1/3$ modulo 1 is at least $2/(3D)$. With $|a_j|\le1$, the remainder costs at most $(D-1)C^n$. Integrating $\tan t\ge t$ between the two angles gives $C/B\le\exp(-\pi^2/(6D^2))$.

For a nonzero $a_k$ project the $D$ roots $e(kw/D)$ onto its direction. Since $k$ is odd these roots run through a regular $D$-gon. The best sign choice puts $+1$ on a contiguous half of the roots and $-1$ on the others, breaking an antipodal tie by assigning one of the tied pair to each half. This is one of the tables $f_s$. Its vector has length $A$ by the geometric sum. Let $\beta\in[0,x]$, $x=\pi/D$, be the absolute angle between that vector and the projection axis. The interval follows because adjacent half-polygons have bisectors $2x$ apart and a sign changes at their midpoint.

The smallest absolute projection of any root is $\sin(x-\beta)$, attained beside an end of the selected half. If the original signs are outside the family, at least one sign differs from this choice. Therefore

$$
|a_k|\le A\cos\beta-\frac2D\sin(x-\beta)
=A\cos x\cos(x-\beta)\le A\cos x.
$$

This also holds when $a_k=0$. The loss is at least $A(1-\cos x)=(2/D)\tan(x/2)\ge\pi/D^2$. In the stated range $(D-1)(C/B)^n<1/D^2$ since $\pi^2>9$. So a table outside the family falls strictly below $AB^n$. Each surviving table has degree exactly $D/2$, as shown above. This proves the claim.

**An implication for arbitrary polynomials.** For $D\ge4$ and $n\ge D^2/3$, no polynomial of degree below $D/2$ can even achieve the stated lower benchmark $(2/\pi)B^n$. Apply [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Statements.lean#L24-L31) at $D/2$ to get $C^n$, then $(C/B)^n\le e^{-\pi^2/18}<2/\pi$. For $D=2$, constants already fall short for $n\ge1$. This establishes the degree needed for that benchmark without resolving which unrestricted polynomial maximizes correlation.

### The million-bit calculation

Take $D=32$, $k=11$, $n=1{,}000{,}000$. The four winning shifts are

$$
s\in\{2,13,18,29\}.
$$

The normalization is exceptionally tight, with $0\le M/B^n-A<2^{-16000}$. The result applies to the symmetric part of the [degree 16 through 31 example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Statements.lean#L54-L57).

For $f_s$ the even coefficients vanish by the sign flip at distance 16. For odd $j$ let $\ell=3j\bmod32$, since $3$ is the inverse of $11$ modulo 32. Changing variables to $y=s-11w$ in the geometric sum gives

$$
a_j=\frac{2}{32\sin(\pi\ell/32)}
\exp\left(i\left[(2s+1)\pi\ell/32-\pi/2\right]\right).
$$

All the other phase factors in the Fourier formula are common since $64\mid n$, and the cosine powers are nonnegative. The two nearest odd modes are $j=11,9$, with $\ell=1,27$ and distances $1/96,5/96$. The remaining 14 odd modes have distance at least $7/96$. Put

$$
a=AB^n,\qquad b=\frac{2\cos^n(5\pi/96)}{32\sin(27\pi/32)}.
$$

The first two summands have lengths $a\ge b$ and angle difference $13(2s+1)\pi/16$. Their sum is largest when $13(2s+1)\equiv\pm1\pmod{32}$, which gives exactly the four displayed shifts. They tie even with the full sum. Adding 16 negates all coefficients, and replacing $s$ by $31-s$ conjugates them up to a common sign.

For any losing shift, the squared norm of the leading pair falls short by at least $2ab(\cos(\pi/16)-\cos(3\pi/16))$. The cosine difference equals $2\sin(\pi/8)\sin(\pi/16)\ge1/16$ by concavity of sine. Divide by the sum of the two norms, at most $4a$, to get a gap of at least $b/32$. The remaining terms have total norm at most $14\cos^n(7\pi/96)$. Relative to $b$ this is at most

$$
224\exp(-12n\pi^2/96^2)<1/64.
$$

Here the exponent uses the same integral of tangent between the angles for distances 5 and 7 in units of $1/96$. Thus even accounting for both tails leaves a strict gap. For the normalized error after the first mode, the distances 1 and 5 give the same difference of squares, so the error is bounded by $15\exp(-12n\pi^2/96^2)<2^{-16000}$. The inequalities follow already from $\pi>3$ and $\log2<0.7$.

## Reproduction and limits

Run from this directory with Python 3 and Lean 4.34.1.

```sh
python3 residue_optimum.py
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Residues.lean
```

* [Python](residue_optimum.py) and [output](residue_optimum.log) check exact degrees by forward differences, parity probabilities by binomial counts and squared correlations by integer arithmetic in the cube roots of unity. They exhaust all symmetric tables up to complementation at selected sizes through $D=16$ and compare all 32 shifts at $n=64,1024,8192$. The million-bit check verifies the indices and rational bounds in the proof, without enumerating the million-bit cube.
* [Standalone Lean](Residues.lean) and [output](Residues.log) prove the class-size and signed-count recurrences for every $n=6k+3$, the cleared strict inequality, and the finite mode and shift checks. The Fourier and exact-degree arguments above are mathematical proofs on paper. These checks do not rebuild the upstream Mathlib development.
