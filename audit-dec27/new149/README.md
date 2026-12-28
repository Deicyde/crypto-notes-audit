# Note 149 · What does the approximating polynomial have to compute?

**No defect found in Definition 1.1 or Theorem 1.2.** The distinction between a bit and its sign changes the exact answer. On two $m$-bit vectors with $m\ge1$, the minimum degree of an integer polynomial in affine parities is **$m+1$ for the inner-product bit and $m$ for its sign**. Allowing error on just one of the $4^m$ inputs brings the bit degree down to $m$. The argument below also gives bounds within a factor of two on the optimal error at every positive degree.

## The hypotheses that matter

* [Definition 1.1 and Theorem 1.2][paper] count NOT gates toward size. [Lean][model] allows signs for free. The [translation][translate] covers the paper’s circuits. The input functions are [all affine functions][affine] over both halves together, including constants. [The split into two halves][split] preserves each joint parity and the parameter $2m$. The advantage uses a single uniform assignment to both halves. All parity answers are evaluated on that assignment.
* [The formal claims][claims] keep the order of the parameters. Part (a) fixes $h\ge1$ and [uses one spare level][size] to get the stated $1/(4h)$. Part (b) [chooses the integer $\ell$][small] before the circuit. Part (c) fixes depth, polynomial exponent and any $\beta<1/3$ before the eventual input threshold. This gives the paper’s $1/3-o(1)$ by taking thresholds for a sequence increasing to $1/3$. There is no endpoint guarantee at $1/3$. See the [earlier model comparison](../../v1-audit/149/README.md).
* In [Lemma 2.2][lemma] and [the Lean predicate][poly], the inputs are bits of affine functions over $\mathbb F_2$, but the approximant uses [integer coefficients and total degree][degree]. For each input, one fixed distribution must give the correct **integer** except with the specified probability. The [actual circuit approximation][approx] uses this predicate. The [advantage proof][adv] checks both $P$ and $1-P$ to control both directions of the bias. Merely matching modulo two would make the ordinary quadratic sum exact.

## Exact degree

Call a function $w$-granular if its [normalized Walsh coefficients][walsh] are integer multiples of $2^{-w}$. The [paper][denom] and [Lean][granular] prove that degree at most $w$ in parities implies this condition. For **integer-valued functions and $w\ge1$**, the converse holds too.

Indeed, write $P(z)=\sum_S c_S\prod_{i\in S}z_i$ on the Boolean cube. Finite differences give integer coefficients. In Walsh inversion expand each character as $\prod_{i\in T}(1-2z_i)$. It follows that $2^{\max(0,|S|-w)}$ divides $c_S$. Conversely every monomial scaled by this factor has parity-degree at most $w$. Start with at most $w$ factors. Each further bit $b$ can multiply the expression by $2b$ without raising the degree, since for any parity factor $a$,

$$
2ba=b+a-(b\oplus a).
$$

A constant term costs at most degree one. This also proves closure under multiplying by $1-2b$. The qualifications matter. The constant $1/2$ is 1-granular and lies outside the integer-valued model. A nonconstant character is 0-granular but degree zero gives only constants.

Write $Q=x\cdot y\pmod2$ and $J=(-1)^Q$. [Every coefficient of $J$][sign] is $\pm 2^{-m}$. The bit $Q=(1-J)/2$ therefore has an odd numerator over $2^{m+1}$ at every nonzero frequency. This proves the two exact degrees and sharpens the [one-sided check $m\le w$][example]. For $m=0$ both functions are constant and both degrees are zero.

## The pointwise and average errors

For $w\ge1$ the optimal worst-input error of a random polynomial **equals** the optimal uniform error of a deterministic polynomial. Averaging yields one direction. For the other, translate a deterministic approximant by a uniform shift $a$ of all $2m$ bits. The correction $b(z)=Q(z+a)\oplus Q(z)$ is affine because $Q$ is quadratic. Return

$$
b(z)+(1-2b(z))P(z+a).
$$

This has degree at most $w$ by the preceding identity. Its error at $z$ is exactly the old error at $z+a$, even when the polynomial takes values outside $\{0,1\}$. The shift law is finite and independent of the input. For $m=0$ the error is always zero at the optimum. At $w=0$ the equality fails for $m\ge1$. Random constants achieve worst-input error $1/2$ and no better, whereas the best deterministic constant errs on $(1-2^{-m})/2$ of the inputs.

For $X\sim\mathrm{Binomial}(2m,1/2)$ set $T_m(w)=\Pr[X\ge m+w]$. Denote the common optimum by $E_m(w)$. For $1\le w\le m$,

$$
\boxed{T_m(w)\le E_m(w)\le T_m(w)+T_m(w+1).}
$$

**Lower bound.** If $P$ has degree at most $w$, then $1-2P$ is $(w-1)$-granular. Its disagreements with $J$ are exactly the bit errors of $P$. The [statement of Lemma 2.3][mask] and its [proof][maskproof] count the terms strictly above $m+w-1$, giving the left side.

**Upper bound.** Change binary coordinates so $Q$ becomes $q(t)=\binom t2\bmod 2$ up to an affine correction, where $t$ is Hamming weight. Explicitly, for pair $i$ numbered from one, use as its two columns the first $2i-2$ unit vectors summed together, plus respectively unit vector $2i-1$ or $2i$. The matrix is triangular with diagonal ones. The polar form of $q$ is the dot product plus the product of the two weight parities. All columns have odd weight. Distinct columns overlap in an even number of places within a pair and an odd number across pairs. This gives exactly the polar form of $Q$, so the difference is affine.

Interpolate $q$ on the $2w$ levels $a=m-w+1$ through $m+w$ by

$$
P(t)=\sum_{j=0}^{2w-1}\Delta^j q(a)\binom{t-a}{j}.
$$

The recurrence $q(t+2)=1-q(t)$ gives $\Delta^{j+2}q(t)=-2\Delta^j q(t+1)$ for $j\ge1$. Hence $2^{\lfloor(j-1)/2\rfloor}$ divides $\Delta^j q(a)$ for $j\ge1$. Expanding $\binom{t-a}{j}$ using $\binom ti\binom{-a}{j-i}$ for $0\le i\le j$ introduces only integers. Each coefficient of $\binom ti$ is divisible by $2^{\max(0,i-w)}$ since $i\le j<2w$. On the cube $\binom ti$ is a sum of $i$-fold conjunctions. The scaled monomial argument and the affine correction therefore fit degree $w$. The omitted lower and upper tails have masses $T_m(w)$ and $T_m(w+1)$.

In particular $E_m(m)=4^{-m}$ exactly. For $w\ge m+1$ the error is zero. For $w=1$, reduction modulo two makes every such polynomial affine, so the Walsh formula and the constant zero give $E_m(1)=(1-2^{-m})/2$. When $m=1$ the two endpoint formulas agree.

### Dependence on the requested error

For $m\ge1$ and $0<\epsilon\le1/4$ the least degree in this probability model is $\Theta(\min\{m+1,\sqrt{m\log(1/\epsilon)}\})$. This concerns **polynomials**, with no restriction on their number of terms. It does not provide a matching circuit upper bound.

For the upper estimate, $\mathbb E e^{s(X-m)}=\cosh(s/2)^{2m}\le e^{ms^2/4}$ by the power series. Markov’s inequality at $s=2w/m$ gives $T_m(w)\le e^{-w^2/m}$. Use the exact polynomial if the required degree exceeds $m$. For the reverse estimate the second inequality of [Lemma 2.3][mask] already forces $w\ge1/2+\sqrt{2m+1}/4$. For $w\le m/4$, the central probability is at least $1/(2\sqrt m)$ by induction using the successive ratio $(2m+1)/(2m+2)$. At offset $j\le m/2$, the ratio to the central probability is at least $e^{-3j^2/m}$, by taking logs of $\prod_{i=1}^j(m-i+1)/(m+i)$. Sum from $w$ through $w+\lfloor\sqrt m/4\rfloor$ to obtain $T_m(w)\ge e^{-3/8-6w^2/m}/8$. For $m/4<w\le m$, use $T_m(w)\ge4^{-m}\ge e^{-23w^2/m}$. These bounds give the stated order, including the exact-degree case below $4^{-m}$.

## Reproduction and limits

Run `sh replay.sh` here with elan, Lean 4.34.1 and Python 3.10 or newer.

* [Degree.lean](Degree.lean) checks the signed correction, pullback and scaled conjunctions. [Exact.lean](Exact.lean) proves both exact degree equivalences for all $m,w$ by a separate integer sum argument. Its cube stores pairs recursively and each affine input is an offset plus any subset of bits. The grammar builds constants, sums, differences and products by one allowed bit. Expansion into monomials and repeated addition for coefficients identify it with the upstream degree predicate. This identification is written, and the files use Std without importing the upstream project.
* [Newton.lean](Newton.lean) proves the finite-difference divisibility and the band endpoints. The general Walsh converse, interpolation argument, probability comparison and asymptotic estimates are written proofs.
* [check.py](check.py) compares both degree tests on all 65,536 four-variable Boolean functions, checks the construction through $m=8$ and tests every shift and input through $m=4$. The [finite log](expected-python.log) gives errors of the displayed interpolation, which need not be optimal. The [runner](replay.sh) compares these results and [24 Lean dependency reports](expected.log).

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/tex/intro.tex#L7-L30
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Definitions.lean#L57-L73
[translate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Examples.lean#L35-L83
[affine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Examples.lean#L19-L21
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/ExplicitBounds.lean#L53-L75
[claims]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Statements.lean#L15-L34
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/SizeBounds.lean#L40-L68
[small]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/SmallAdvantage.lean#L15-L36
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/tex/count.tex#L13-L21
[poly]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Definitions.lean#L94-L103
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/MvPolynomial/Defs.lean#L14-L20
[approx]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Approximation.lean#L124-L146
[adv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Hardness.lean#L24-L42
[walsh]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Fourier/Definitions.lean#L53-L56
[denom]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/tex/count.tex#L5-L13
[granular]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Granularity.lean#L65-L77
[sign]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Granularity.lean#L79-L106
[example]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Examples.lean#L153-L158
[maskproof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/ExplicitBounds.lean#L90-L100
[mask]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Statements.lean#L67-L71
