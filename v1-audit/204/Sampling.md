# Note 204 · Is the expected running time necessary?

**The exact rejection probabilities of the constructed tests cannot be reproduced with any fixed finite budget of fair bits.** This concerns the verdict on a word, even if we allow a completely different implementation. At each individual distance from $2$ through $50d$ some word witnesses the obstruction. In particular it occurs on words covered by the soundness guarantee for every $d$.

**Neither theorem fails.** [The paper][time] allows expected polynomial time to sample a description. [Lean prints the finite list][print] in polynomial time and [explicitly leaves out][omission] the time to sample the single parity check. We give the missing sampling argument and a bounded alternative preserving every numerical guarantee, including the exact marginal at every position. The alternative changes the distribution.

## Two errors already detect the difference

Use the [construction feeding Theorems 1.1 and 7.2][calls], separately with each theorem's parameters. Write $N=2^n$, $b=2^K$ and $s=N/b$. Each [random bucket][bucket] contains exactly $s$ positions and reads any fixed position with probability $u=1/b$. Let $p_S$ be the probability it sees an odd number of errors in a set $S$.

The labels identify positions with an [eigenspace][space] over the field of order $2^e$ by a [binary linear bijection][label]. Thus $e\mid n$. The [chosen field][prime] has prime $e>40K^3$ and $K\ge400d$. The weaker conditions $e$ prime and $0<K<e$ suffice for the pair calculation.

For $z\ne0$ let $r_z$ be the probability that the linear hash sends $z$ to zero. Multiplying the label by a nonzero field scalar leaves $r_z$ unchanged. Indeed the [hash rows][row] are sums of traces of coefficient times symbol. Multiplying all seed coefficients by the scalar permutes the [uniform seeds][seed] and precomposes the hash by an invertible binary map. This also preserves the event of surjectivity used for conditioning. This uses the multiplicities in the printed list. The field is an auxiliary choice made by the construction. We do not assume every distribution satisfying the abstract theorem has this symmetry.

Every nonzero orbit has size $Q=2^e-1$. Each surjective hash has exactly $s-1$ nonzero kernel elements. Taking one representative per orbit gives

$$
\sum_{\text{representatives }z} r_z=\frac{s-1}{Q},
\qquad
p_{\{0,z\}}=\frac2b(1-r_z).
$$

The fraction is reduced because $\gcd(e,n-K)=1$. Consequently the least common multiple of the odd parts of the reduced denominators of the pair probabilities is divisible by $Q$. Different prime factors may have different witnesses.

## The obstruction at each required distance

Fix $h$ with $2\le h\le50d$, put $r=h-2$ and let $L_h$ be the analogous odd common denominator of the probabilities $p_S$ for $|S|=h$. These words have actual distance $h$ from the code, since the construction gives [minimum distance greater than $100d$][distance].

For any fixed pair $U$, sum $p_S$ over all $h$-sets containing $U$. The result is a dyadic rational (denominator a power of two) plus $H_r p_U$, where

$$
H_r=[x^r] (1-x)^{s-2}(1+x)^{N-s-2}.
$$

To check this, sum the signs $(-1)^{|S\cap B|}$ for a bucket $B$ and use $p_S=(1-\mathbb E\,\mathrm{sign})/2$. If $|U\cap B|=0,1,2$, the sign sums are coefficients of the displayed polynomial multiplied by $(1-x)^2,-(1-x)(1+x),(1+x)^2$, respectively. The three probabilities are $1-u-p_U/2,p_U,u-p_U/2$. The coefficient of $p_U$ in the expected sign multiplier is exactly $-2$. Hence $Q\mid H_r L_h$.

Could $H_r$ itself absorb all of $Q$? Put $A_j=b^j j! H_j$. Logarithmic differentiation of the polynomial gives $A_0=1$, $A_1=(b-2)N$ and

$$
A_{j+1}=(b-2)N A_j+b^2j(j+3-N)A_{j-1}\qquad(j\ge1).
$$

Since $N\equiv1\bmod Q$, we may replace $N$ in this integer recurrence by one. The resulting values $a_j$ are positive and satisfy $a_j\le b^{2j}$ through $j=r$, by induction using $(b-2)+j(j+2)\le b^2$. Thus

$$
0<a_r\le 2^{2Kr}<Q,\qquad Q\mid a_rL_h.
$$

In particular $L_h\ge Q/a_r>1$. This holds at $h=\max(2,d)$, where both tests must reject with the promised probability. [Layer.lean](Layer.lean) checks the recurrence comparison, the coprimality and the resulting impossibility of clearing the divisor with arbitrary powers of two. The large lower bound on $e$ in this step is from [the actual choice of prime][prime], beyond what the abstract parameter record needs.

## The final verdict still has an odd denominator

* In [Theorem 1.1][many], $t=\lfloor b/d\rfloor$ independent checks reject with probability $1-(1-p_S)^t$. The odd common denominator at weight $h$ becomes exactly $L_h^t$.
* In [Theorem 7.2][one], set $\alpha=2^{-\kappa}$, $m=2^{K-\kappa+1}+1$, $F(x)=(1-(1-2x)^m)/2$ and $f=F(u)$. The rejection probability is $(\alpha/f)F(p_S)$. Its odd common denominator is divisible by $L_h^m$.

Indeed for $p_S=a/c$ reduced and any odd prime dividing $c$, both $c-a$ and $c-2a$ are units at that prime. The denominator therefore retains the prime's full multiplicity times the power. The [thinning coin][thin] $\alpha/f$ has a power of two as its reduced numerator and cannot cancel an odd factor.

A decision procedure using at most $B$ fair bits has dyadic probabilities by padding every run to $B$ bits. This proves the claimed obstruction even on any one of the weight layers inside the soundness range.

## Exact sampling and a bounded alternative

**Exact distribution.** Keep the printed list with repeats. Sample each index by drawing enough bits for the next power of two and retrying out-of-range draws. Sample an independent uniform bucket offset with $K$ bits. For the single check use the same rejection method on the denominator of $\alpha/f$ and compare with its numerator. Each such draw needs fewer than two trials on average. The number of draws and the coin parameters are constants for fixed theorem parameters. A check is described by the selected matrices, offsets and the branch. Its value at one position takes polynomial time in $n$, as claimed. This does not include reading an entire length-$N$ word.

**Bounded fair bits.** For a uniform choice among $J$ tuples of list indices, reduce a uniform integer of $\lceil\log_2 J\rceil+w$ bits modulo $J$. Each tuple retains at least $1-2^{-w}$ times its intended mass. Keep all offsets independent and exact. For the ordinary test take $w=8$. Its [actual rejection bound][many] on far words still gives

$$
(255/256)(0.297-0.297^2/2)>1/4 .
$$

For the single check take $w=2\kappa$. Rounding just the thinning coin could spoil the [exact marginal requirement][statement]. Instead choose a power of two $D\ge4m$ and set

$$
\lambda=\lfloor D\alpha/f\rfloor/D,\qquad \mu=(\alpha-\lambda f)/u .
$$

With probabilities $\lambda,\mu,1-\lambda-\mu$ output the sum modulo two of $m$ buckets, a single bucket, or zero. All three probabilities are dyadic. From [the parameter bounds][params], $2\alpha\le m u\le(5/2)\alpha\le5/32$ and $m u(1-m u)\le f\le m u$. Hence $\lambda\le16/27$ and $0\le\mu\le m/D\le1/4$. Even for a fixed tuple of hashes the independent offsets give read probabilities $f,u$ on the two nonzero branches. Thus every position has read probability exactly $\lambda f+\mu u=\alpha$. All supported checks are in the dual and meet the weight cap.

For $a=\min(\Delta,d)$, the [odd-sum estimate][ratio] gives rejection at least $(1-\varepsilon/2)^2 a f$ before tuple rounding on the sum branch, by retaining the square in the proof. One bucket gives at least $(1-\varepsilon/2)a u$. Combining the branches after rounding gives at least

$$
(1-\alpha^2)(1-\varepsilon/2)^2a\alpha
\ \ge\ (1-\varepsilon)a\alpha,
$$

since $\alpha\le\varepsilon/(8d)$. This gives bounded polynomial time for sampling descriptions on the same codes. It leaves the original expected-time claim intact.

## Checks and limits

[Layer.log](Layer.log) records the standalone denominator checks. [Mixture.lean](Mixture.lean) verifies that the replacement probabilities fit, that their marginal is exact and that the two branch bounds imply soundness for all admissible parameters. See [Mixture.log](Mixture.log). The orbit argument, coefficient extraction, and implementation of the samplers are written arguments. [The exact replay](buckets.py) tests projections after uniform nonzero scalar multiplication on fields of sizes 32, 128 and 2,048, including the composite orbit size 2,047. These are small models of the symmetry. They do not instantiate the huge Tanner construction. The [log](buckets.log) also includes 1,398 recurrence checks, 255 checks of the alternative mixture and 6,000 tuple-rounding checks. No upstream rebuild.

With Lean 4.34.1 and Mathlib on LEAN_PATH, run

~~~sh
lean -j1 -DautoImplicit=false Layer.lean
lean -j1 -DautoImplicit=false Mixture.lean
python3 -B buckets.py | diff -u buckets.log -
~~~

[time]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/tex/test.tex#L49-L64
[print]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Explicit.lean#L63-L85
[omission]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/README.md#L44-L46
[calls]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Main.lean#L20-L86
[bucket]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/Buckets.lean#L46-L81
[space]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Construction/Labels.lean#L52-L58
[label]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Construction/Labels.lean#L90-L98
[prime]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Construction/Constants.lean#L64-L94
[row]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Construction.lean#L25-L62
[seed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/WindowHash.lean#L19-L46
[distance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/Buckets.lean#L129-L157
[many]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/ManyChecks.lean#L32-L87
[one]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/OneCheck.lean#L62-L74
[thin]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/OneCheck.lean#L124-L129
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/OneCheck.lean#L110-L165
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Statements.lean#L63-L75
[ratio]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/OneCheck.lean#L38-L59
