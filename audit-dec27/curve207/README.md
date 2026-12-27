# Note 207 · The sharp lower factor in Theorem 3.1

**At frequency $1/8$ with $D=8$, the theorem’s upper bound is one at every length. The best correlation strictly decreases with every added bit.** This holds at every frequency $j/D$ with $j$ odd and $D\ge8$ a power of two, even when the optimizer may be an arbitrary Boolean function. In the [plotted case from finding 110](../../v1-audit/207/Arch.md), $D=4$, the factor can [alternate above and below the curve](#a-direct-test-of-the-plotted-case-d--4) for arbitrarily many steps.

**Theorems 1.1 and 3.1 survive.** In fact, the $2/\pi$ in the lower bound of [Theorem 3.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/waves.tex#L5-L11) is the best constant that works independently of $D$. Even allowing *all* polynomials of degree below $D$ in the lower bound cannot improve it. We compute the best factor for each $D$ and its first correction at finite length. Near the worst frequencies, every maximizing polynomial is one of the paper's shifted binary digits once the length is sufficiently large.

## What is being optimized?

Fix a power of two $D\ge2$ and use the [source definition of correlation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Definitions.lean#L40-L53). Let $W$ be the number of ones in a string $X$ of $n$ independent fair bits, and put

$$
M_n(\theta)=\max_{\deg P<D}
\left|\mathbb E\,(-1)^{P(X)} e^{2\pi i\theta W}\right|,\qquad
B(\theta)=\cos\big(\pi\,\operatorname{dist}(\theta,D^{-1}\mathbb Z)\big),\qquad
K_n=\min_{\theta\in\mathbb R}\frac{M_n(\theta)}{B(\theta)^n}.
$$

Here $P$ ranges over polynomials modulo two. The [distance to the grid](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Definitions.lean#L60-L61) is the source’s `mismatch`. The maximum is over finitely many functions. The minimum exists by periodicity and continuity. Both the [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/waves.tex#L47-L58) and [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Statements.lean#L102-L109) give a bound at each length. The [caption](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/waves.tex#L13-L28) describes the factor for one extra bit. The [proof by taking copies](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/EveryFrequency.lean#L106-L123) uses copies of one fixed polynomial.

Write $D=2m$, $x=\pi/D$, $q=\cos(2x)$ and $c=1/(m\sin x)$. The minimum has the following behavior.

* $\inf_{n\ge0} K_n=c$. For $D=2$ the ratio is always one. For $D=4$ the value $c=1/\sqrt 2$ is attained at $\theta=1/4$ for every $n\ge1$. For $D\ge8$ the infimum is never attained at finite length.
* For each fixed $D\ge8$, put $G_n=1$ for odd $n$ and $G_n=q^2$ for even $n$. Then as $n\to\infty$,

$$
K_n=c+\left(\frac{2G_n}{c\,m^2(q^2-\sin^2 x)}+o(1)\right)q^{2n}.
$$

At $\theta=1/D$ the gap above $c$ has the larger order $q^n$. To obtain the smaller gap we move the frequency away from a grid point by an amount of order $1/n$. The estimates below allow the frequency to change with $n$.

This concerns the lower bound relative to the exponential upper bound. It does not establish a gap between symmetric and general polynomials. The argument leaves the paper's [question at frequency $1/3$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/open.tex#L3) unanswered. [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/Three.lean#L49-L57) specializes to that frequency, and [Corollary 4.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/circuits.tex#L5-L15) uses the upper bound alone. Neither needs a ratio between consecutive optima.

## What happens on the grid?

The [square wave in Step 4](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/waves.tex#L56-L58) gives the factor $c$ before the paper rounds it down to $2/\pi$. At $\theta=j/D$ with odd $j$, this family also contains every optimum. To see this, maximize first over all sign functions and project the resulting complex sum onto its own direction. Every term must have positive projection after its sign has been chosen. A negative projection could be reversed to increase the sum. Flipping a single perpendicular term would strictly increase the norm too.

Thus a maximizer takes one sign on a semicircle of residues $jW\bmod D$ and the other sign on the rest. These signs are given by

$$
f_s(W)=(-1)^{\lfloor(jW-s)/m\rfloor},\qquad 0\le s<m,
$$

up to complement, with the boundary moved between adjacent phases. Each is the sign of a [polynomial of degree at most $m$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/waves.tex#L32-L39), as in the [formal construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/EveryFrequency.lean#L125-L145).

Pair opposite residues, so the remaining $m$ directions are $1,\zeta,\ldots,\zeta^{m-1}$ where $\zeta=\exp(2\pi i/D)$. The folded probabilities $p_t=\Pr[jW\equiv t\bmod m]$ tend to $1/m$. Indeed every nonconstant Fourier coefficient has magnitude at most $q^n$. For equal probabilities each of the semicircle sums has norm

$$
\frac1m\left|\sum_{t=0}^{m-1}\zeta^t\right|=c.
$$

This proves sharpness for fixed $D$, and letting $D$ tend to infinity gives $2/\pi$. For $D=4$ the two folded probabilities are already equal at every positive length. For $D=2$ the nearest grid frequency can be canceled exactly by a constant or parity.

**Strict descent.** For $D\ge8$, condition a maximizing function on its last bit. Its complex mean is the midpoint of two vectors, each of norm at most the previous optimum. Equality of the successive optima would require identical vectors of maximal norm. At their common direction the chosen signs on each folded direction are forced, with arbitrary choices for directions absent in both halves. Write $N_t$ for the counts of $jW\bmod m$ on the first $n-1$ bits. The second half shifts these counts by $j$. Equality gives

$$
\sum_{t=0}^{m-1} \sigma_t(N_t-N_{t-j})\zeta^t=0,\qquad \sigma_t\in\{-1,1\}.
$$

The minimal polynomial of $\zeta$ is $X^m+1$, by Eisenstein at two after translating by one. All coefficients must vanish. Since $j$ is odd, this makes the counts uniform. Their Fourier coefficient at the inverse of $j$ modulo $m$ has normalized magnitude $q^{n-1}>0$, a contradiction.

## Why nearby optimizers must also be shifted digits

Let $\theta=j/D+\delta$ with $|\delta|\le1/(2D)$ and $j$ odd. Put $\epsilon=\pi|\delta|\sqrt n$ and $\eta=(m-1)q^n$. Every optimum of degree below $D$ is one of the same shifted digits up to complement whenever

$$
2\epsilon+\eta < \min\left\{c(1-\cos(x/2)),\ 2^{2-D}\sin(x/2)\right\}. \tag{1}
$$

In particular this holds eventually for every fixed $D$ and $|\delta|=O(1/n)$.

1. Center the extra phase by multiplying by $\exp(-\pi i n\delta)$. The complex average of any fixed sign function changes by at most $2\pi|\delta|\,\mathbb E|W-n/2|\le\epsilon$. An optimizer at the perturbed frequency therefore has norm at least $c-2\epsilon$ at the grid frequency.
2. Project the latter average onto its own direction. Fourier inversion gives $\sum_t |p_t-1/m|\le\eta$. With uniform folded probabilities the largest projection in this direction is $c\cos\Delta$, where $\Delta$ is the angle to the nearest semicircle sum. Indeed all the uniform semicircle sums have norm $c$, are spaced by $2x$, and one of them maximizes the projection. With the actual probabilities the projection is at most $c\cos\Delta+\eta$. The first bound in (1) forces $\Delta<x/2$.
3. At the center of this sector the nearest direction to a perpendicular is at angle $x$ from that perpendicular. Thus every input contributes at least $\sin(x/2)$ in absolute projection. Disagreement with the optimal signs on a fraction $\mu$ of inputs costs at least $2\mu\sin(x/2)$. Distinct polynomial functions of degree below $D$ disagree on at least a $2^{1-D}$ fraction. The second bound in (1) rules this out.

For the distance claim, split at the last bit. If the two differences between corresponding restrictions are identical, the disagreement fraction is unchanged on passing to either restriction. Otherwise their sum is nonzero of degree one less, and every disagreement of the sums requires a disagreement on at least one branch. This proves the bound by induction. The [formal degree definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/MvPolynomial/Defs.lean#L14-L26) reduces to this recursion on Boolean inputs by replacing every positive power of a variable by that variable. Writing the restrictions as $A,B$, the polynomial is $A+t(A+B)$ in the last bit $t$. The degree bound $d$ requires degree at most $d$ for $A$ and at most $d-1$ for $A+B$, with $A=B$ at $d=0$.

## A direct test of the plotted case D = 4

**For any chosen horizon $N≥2$, one frequency in the plotted arch makes the true one-bit factor alternate above and below the plotted value at every step from length 1 through $N$.** Choose $\theta=1/4+\delta$ with $0<\pi\delta≤1/(64\sqrt N)$ and put $v=\tan(\pi\delta)$. For $1≤n≤N$ we have

$$
\frac{M_n(\theta)}{B(\theta)^n}=\frac1{\sqrt2}
\begin{cases}
1+v^n & n\ \text{odd},\\
\sqrt{1+v^{2n}} & n\ \text{even}.
\end{cases}
$$

Here (1) applies since $\eta=0$, $2\epsilon≤1/32$, $c>2/3$, $\sin(\pi/16)≥3/16$ and $\sin(\pi/8)≥3/8$. For the last two estimates use the chord of sine on $[0,\pi/6]$. Thus it suffices to check the two shifted digits. Multiplying their signs by $i^W$ gives $1,i$ respectively on even and odd weights for the first digit, and $-1,i$ for the second. The centered phase divided by $B^n$ has mean 1, and its product with $(-1)^W$ has mean $(-iv)^n$. Splitting into even and odd parts gives the formula.

From odd to even the ratio falls strictly. From even to odd it rises strictly because $v^{2n}≤v^{n+1}$. Consequently the measured factor $M_{n+1}/M_n$ is strictly below $B$ on the first kind of step and strictly above $B$ on the second. For instance, $v=1/1024$ works through length 256. The frequency may depend on the horizon in this construction.

## The first correction at finite length

Assume $D\ge8$. When the nearest grid numerator $j$ is even, reduce $j/D$ to a fraction with denominator $D'<D$. Step 4 with that denominator gives a factor $2/(D'\sin(\pi/D'))>c$, since $\sin u/u$ decreases on $(0,\pi/2]$. For $D'=1$ just use the constant function, with factor one. Thus only odd $j$ can approach $c$.

For odd $j$, let $r$ be its inverse in $\{1,\ldots,m-1\}$ modulo $m$, and let $h=(m-1)/2$. Rotate the correlation sum for $f_s$ by $\exp(-2ix(s+h)-\pi i n\delta)$ and divide by $B^n$. The resulting complex number is

$$
U_s=\frac{\mathbb E\left[e^{2\pi i\delta(W-n/2)}
                    e^{2ix(((jW-s)\bmod m)-h)}\right]}{\cos^n(\pi\delta)}.
$$

Here $s=0,\ldots,m-1$. Set $\psi_s=\pi(n-2r(s+h))/m$ and $R_k=\cos(2kx)-\tan(\pi\delta)\sin(2kx)$. The exact finite Fourier expansion is

$$
U_s=\sum_{-m/2<k\le m/2}
\frac{(-1)^{kr}}{m\sin((1-2kr)x)}\, e^{ik\psi_s} R_k^n. \tag{2}
$$

Indeed the Fourier coefficient of $e^{2ix(t-h)}$ on $0\le t<m$ at index $\ell$ is
$e^{-2\pi i\ell h/m}(-1)^\ell/(m\sin((1-2\ell)x))$ by a geometric sum. Take $\ell=kr$. Then $\ell j\equiv k\bmod m$, and the binomial mean of $e^{2\pi i(\delta+k/m)W}$ is $e^{\pi i n(\delta+k/m)}\cos^n(\pi(\delta+k/m))$. This gives (2).

Write
$$
a=\frac1{m\sin((2r-1)x)},\qquad b=\frac1{m\sin((2r+1)x)},\qquad
v=\tan(\pi\delta)\tan(2x),\qquad
p=a q^n(1-v)^n,\quad u=b q^n(1+v)^n.
$$

The terms $k=0,1,-1$ sum to

$$
V_s=c+(p-u)\cos\psi_s + i(p+u)\sin\psi_s .
$$

Both $p,u$ are positive. By orthogonality across $s$,
$\max_s |U_s|^2\ge c^2+p^2+u^2$. This proves the strict finite-length assertion for all odd $j$ without assuming (1). For $|\delta|=O(1/n)$ the remaining terms in (2) are uniformly $o(q^{2n})$, since $\max_{|k|\ge2}|\cos(2kx)|=\cos(4x)<q^2$ among the indicated indices. In particular at $\theta=1/D$ we have $r=1$, $a=c>b$ and

$$
M_n(1/D)=c+\left((c-b)\sqrt{G_n}+o(1)\right) q^n.
$$

The angles $\psi_s$ are all the multiples of $\pi/m$ of one parity, even multiples for odd $n$ and odd multiples for even $n$. Thus both $\max_s\cos\psi_s$ and $\max_s|\sin\psi_s|$ equal $\sqrt{G_n}$.

### Achieving the smaller gap

Select $r=m/2-1$ and choose $j$ inverse to $r$ modulo $m$. This minimizes

$$
ab=\frac1{m^2(\sin^2(2rx)-\sin^2 x)}
\quad\text{over odd }r,\qquad
A=\min ab=\frac1{m^2(q^2-\sin^2 x)}.
$$

The odd integers nearest $m/2$ are $m/2\pm1$. For positive $n$ choose $\delta$ near zero by solving

$$
\tan(\pi\delta)\tan(2x)=
\frac{a^{1/n}-b^{1/n}}{a^{1/n}+b^{1/n}}.
$$

This is of order $1/n$, since $a\ne b$. For sufficiently large $n$ the nearest grid numerator is $j$ and (1) holds. Now $p=u$, so the leading displacement from $c$ is purely imaginary. Since $pu=ab\,q^{2n}(1-v^2)^n=(A+o(1))q^{2n}$, the largest squared modulus is

$$
\max_s |U_s|^2=c^2+(4A G_n+o(1))q^{2n}.
$$

By (1) this covers every optimizer of degree below $D$.

For an explicit cutoff, take $D=8$. Here $r=j=1$, $a/b=1+\sqrt2<e$ and $\tan(2x)=1$. The tuned $v$ is $\tanh(\log(a/b)/(2n))<1/(2n)$. For $n\ge2^{18}$ we have $2\epsilon\le1/512$ and $\eta=3\cdot 2^{-n/2}\le1/2048$. Their sum is below $1/400$, whereas both bounds in (1) exceed $1/400$ by $c>1/2$ and $\sin t\ge3t/\pi$ on $[0,\pi/6]$.

### Why no other frequency does better to first order

Take any minimizing frequency at each length. The preceding construction gives $K_n^2\le c^2+O(q^{2n})$. Hence $j$ is odd for all sufficiently large $n$. By the orthogonality bound both $p$ and $u$ are $O(q^n)$. Thus $(1+|v|)^n$ stays bounded and $|\delta|=O(1/n)$. In particular $pu=(ab+o(1))q^{2n}$. At a phase with $\sin^2\psi_s=G_n$, average the squared moduli at $s$ and $s+m/2$ modulo $m$. The two phases are opposite, and the average for $V$ is exactly

$$
c^2+4puG_n+(p-u)^2.
$$

This gives $K_n^2\ge c^2+(4A G_n+o(1))q^{2n}$. Taking square roots yields the claimed correction. The lower estimate only uses the shifted digits, so the same asymptotic holds if the lower witness must have degree at most $m$ and count modulo $D$, exactly as in the theorem.

## Reproduction and scope

Run `sh audit-dec27/curve207/replay.sh` in the audit checkout with Lean 4.34.1 and Python 3.10 or newer. The [runner](replay.sh) compares [18 axiom reports](expected.log) and the [numerical log](check.log).

* [Separation.lean](Separation.lean) proves the disagreement bound for all dimensions and degree budgets in the recursive Boolean model. [Pair.lean](Pair.lean) verifies the midpoint equality condition and the formulas for opposite phases, balancing and the shifted product over an ordered field. [Selection.lean](Selection.lean) checks the two exclusion inequalities and the numerical thresholds used for $D=8$.
* [Alternation.lean](Alternation.lean) checks the cutoff inequalities for degree below four and both comparisons of the squared ratios. [four.py](four.py) evaluates the two shifted digits by an independent integer binomial sum at [256 successive lengths](four.log).
* [check.py](check.py) compares (2) to a direct binomial sum using 104-digit decimal arithmetic. At $D=8,16$ it also enumerates all folded sign patterns for each odd numerator below $m$ at lengths 1 through 20. At $D=8,16,32$ it tests the two gap formulas at both parities. The tuned tests compare the shifted digits. The displayed test lengths can be below the sufficient cutoff in (1).
* The Fourier expansion, the projections, the limit estimates and the link between the recursive model and the original polynomial definition are written arguments. The numerical tests are cross-checks. This package does not rebuild the source proofs.
