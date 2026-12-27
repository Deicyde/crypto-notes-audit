# Note 204 · A small set that traps the walk

**Separating pairs alone does not ensure that a walk leaves small sets.** Take the [paper’s choice][sse] of parameters with $\eta=1/4$. There is a family that satisfies every clause of [the hash condition][counts] at $\gamma=1/2$ if we require separation only for pairs. It has the promised many large eigenvalues. Yet the walk stays in a set of the prescribed small size with probability **$3/4+2^{-58}$**, where [the bound][bound] would require at most **$1/4$**. Even changing the walk while preserving each coordinate’s flip probability cannot fix this example.

**Theorem 1.2 survives.** This tests a weakening, starting from the affine example in [the earlier check of finding 22](README.md). We now use the required spectral cutoff, calculate the actual return probability and give a second construction with a polynomial-time list of hashes. Both examples violate the real separation condition. Neither refutes a theorem that assumes it. The issue with [the definition of influence][influence] does not enter the small-set proof.

## A family with the right error count at every distance

Fix the number $K$ of output bits, which may be any large even integer. Write positions as $(b,z)$, with $b$ a string of $K-1$ bits and $z$ a string of $m\ge2$ bits. A member of $V$ is an independent choice of an affine Boolean function of $z$ in each block $b$. With $n=K-1+m$ and $N=2^n$ positions,

$$
\dim V=2^{K-1}(m+1)=O_K(n).
$$

Translations permute the blocks and translate their affine functions. Choose a uniform linear form $L$ with $L(e_1)=1$ and use the hash $(b,z)\mapsto(b,L(z))$. It is onto and its bucket indicators lie in $V$. Adding the paper’s independent uniform offset just renames the buckets. Different blocks always separate. Within a block the probability is one for a difference $e_1$ and $1/2$ for any other nonzero difference. Three positions in one block never separate.

For an error pattern in a block let $t$ be the parity of its size and $v$ the sum of its locations in the binary vector space. These two values determine its syndrome, meaning its action on every check in $V$. Its distance to the dual code is the least number of errors giving that syndrome. The two pushed bits are $L(v)$ and $t+L(v)$. Put $q=2^m$.

| Syndrome | Number | Distance | Expected odd buckets |
| --- | ---: | ---: | ---: |
| $(0,0)$ | 1 | 0 | 0 |
| $(1,v)$ | $q$ | 1 | 1 |
| $(0,e_1)$ | 1 | 2 | 2 |
| $(0,v)$, $v\ne0,e_1$ | $q-2$ | 2 | 1 |

An odd syndrome uses the one error at $v$. A nonzero even syndrome uses the two at $0,v$. Distances and counts add across blocks, so the expected count is at least half the distance **without any cap**. This proves the full counting condition for every $d$. The dual minimum distance is four, witnessed by a plane in one block.

## Exact failure at the published cutoff

Use $\rho=3/4$ and $d=15$, the first positive integer satisfying $\rho^d\le(\eta/2)^2$. Let $S$ consist of the words that vanish throughout one fixed block. Its density is $1/(2q)$. The first $m$ that meets the [paper’s size cutoff][sse] is 53.

$$
2^{-54}\le\beta=\frac{1}{64\cdot9^{15}}<2^{-53}.
$$

The [Poisson noise][noise] assigns a character of mean odd count $u$ eigenvalue $\rho^u$. This identity needs only bucket membership. A uniform bucket violates the character with probability $u/2^K$, and averaging the sign over a Poisson number of steps gives $\exp(-u\log(1/\rho))$. Thus all $N$ distinct single-position characters have eigenvalue $\rho$. If $M=|V|$, then $N\ge M^{1/2^{K-1}}$ for $K\ge2$.

The indicator of a zero block is the average of all $2q$ characters on that block. The conditional return probability from $S$ is therefore the average of their eigenvalues, using the table above.

$$
\Pr[\text{return to }S]=\frac{1+(2q-2)\rho+\rho^2}{2q}
=\rho+\frac{(1-\rho)^2}{2q}.
$$

At $m=53$ this gives the claimed value. Letting $m$ grow defeats every fixed positive density cutoff. In fact, for any step law on $V$ that flips each position with probability $\eta/2$, the expected weight of a step in that block is $q\eta/2$. Any nonzero affine function there has weight at least $q/2$. The chance to leave $S$ is consequently at most $\eta$. This argument uses no independence of the flips.

## Does the list length explain the failure?

The first family has $2^{m-1}$ hashes. This is optimal for it. Restrict any hash with bucket indicators in $V$ to the block. The image there has dimension at most one, since otherwise a nonempty fiber of relative size at most $1/4$ would be an affine Boolean indicator. Separation on that block is thus represented by a random linear form $L$, allowing the zero form. Pair separation gives $a_v=\mathbb E(-1)^{L(v)}\le0$ for $v\ne0$. Orthogonality gives $\sum_v a_v=q\Pr[L=0]\ge0$ and $a_0=1$. Hence $\sum_v|a_v|\le2$. Fourier inversion bounds every atom by $2/q$.

**The specific cutoff can still fail with a polynomial-time list at unbounded lengths.** Keep $m=53$ fixed. In the next construction the bad density stays $2^{-54}$. It does not rule out choosing a smaller constant $\beta$ for that family.

Use the actual [hash theorem with its list algorithm][list] on a second set of coordinates $z$, with check space $W$, cutoff $6d$, and loss $\delta=2^{-m}$. Its dual distance exceeds $12d$ by [bucket separation][maps]. On positions $(a,z)$ with $a\in\mathbb F_2^m$ take

$$
V=\{ f_0(z)+\textstyle\sum_{i=1}^m a_i f_i(z): f_0,\ldots,f_m\in W\}.
$$

Hash to $(L(a),\phi(z))$ using independent choices, now taking $L$ uniform on **all nonzero forms** and $\phi$ from the base list. Here $W$ and its hash satisfy the full theorem before taking this product. The list grows by a fixed factor $2^m-1$, the dimension by $m+1$, and the input length in bits by $m$. This preserves polynomial time and the linear dimension bound. The added output bit permits any sufficiently large even target $K$ because Lean allows odd base sizes. Translations, surjectivity and bucket membership follow from the base and the displayed formula. Pairs separate with probability at least $1/2$. For fixed $z$, restriction of $V$ onto the $a$ coordinates gives all affine functions, since $W$ contains constants. The same small set and the bound on leaving it apply. The distinct evaluations also retain the single-position eigenvalues.

### Checking the error count for the product

A syndrome consists of $b,v_1,\ldots,v_m\in W^*$, one functional per coefficient. Let $s$ be minimum error weight on $W^*$ and $\Delta$ the minimum weight on the product. Write $y_L=\sum_i L(e_i)v_i$. After grouping by the first bit, the two base syndromes are $y_L$ and $b+y_L$. The conditional expected count is at least

$$
(1-\delta)\left(\min(s(y_L),6d)+\min(s(b+y_L),6d)\right).
$$

* If $s(b)>2d$, the sum inside parentheses is at least $2d$ by the triangle inequality. If at least half of **all** forms, counting the zero form, have $s(y_L)>2d$, this occurs for at least half of the nonzero forms too. In either case the average count is at least $(1-\delta)d\ge d/2$.
* Otherwise the forms whose images have weight at most $2d$ comprise more than half the group. Every form is a sum of two of them, so every $s(y_L)\le4d$. Take the shortest representatives of these images. They add exactly, since any discrepancy is a dual word of weight at most $12d$. Adding the representative of $b$ also gives the shortest representative of $b+y_L$, by the same distance bound and $s(b)\le2d$. Neither cap is active.

In the second case these representatives give, at each $z$, a bit $t$ for $b$ and an $m$-bit vector $v$ whose scalar image is $L(v)$ for each $y_L$. They realize the product syndrome with the local costs in the first table. Their sum of costs is at least $\Delta$. For nonzero $v$, $\Pr[L(v)=1]=q/(2(q-1))$. Thus for even nonzero syndromes the expected projected cost retains a fraction $q/(2(q-1))$ of the local cost. For odd syndromes it retains all of it. Multiplying the smaller fraction by $1-\delta=1-1/q$ gives exactly $1/2$. This proves the required lower bound in all cases.

## What actually suffices

The real argument [uses the distance][walk] to get fourth moments and distinct characters. For these parameters **nine positions already suffice** in the separation clause, versus the stated 1,500. Indeed a nonzero dual word of weight $w\le60$ meets every bucket evenly. If $w<9$, injectivity on its support is impossible. Otherwise pair its positions within buckets. A separated nine-subset takes at most one member per pair. The [averaging bound](README.md) increases with $w$ and here gives at most

$$
\frac{2^9\binom{30}{9}}{\binom{60}{9}}=\frac{29440}{59413}<1/2.
$$

So separation through nine forces distance above $4d=60$. This is a sufficient condition, with no claim that nine is minimal.

There is also a distinction between the fixed walk above and **existence** of a suitable walk. Suppose the [hash supply][list] is available for every positive loss, with bucket membership, surjectivity, invariance, the full count guarantee and just the requirement that evaluations at different positions are distinct on $V$. For any requested $d,\gamma$, ask for cutoff $D=\max(d,2)$ and loss $\delta\le\min(1/2,\gamma/\binom{100d}{2})$. A pair has distance exactly two since the evaluations differ and the constant one belongs to $V$. Its odd count is twice the indicator of separation. The count guarantee forces each pair to collide with probability at most $\delta$. A union bound reconstructs the **full** separation clause at the original parameters, and the count guarantee only improves. Thus both [Theorem 1.2][walk] and [Theorem 8.1][majority] still follow from this weaker supply. This repair changes the requested parameters. It does not justify weakening the assumption on a particular walk at $\gamma=1/2$.

## If evaluations can repeat, the influence condition can lose all balanced functions

Without even distinct evaluations, the odd-count guarantee alone allows a different family. Project the first $K$ of $n>K$ bits and let $V$ consist of all functions of those bits. This single hash is onto, its bucket indicators are in the translation-invariant space $V$, and the odd count is **exactly** the distance to the dual for every word. Indeed, the dual demands even parity in each fiber, so one error fixes each odd fiber. The dimension $2^K$ is constant as $n$ grows. The number of vertices does not grow, and the dual has distance two.

Each position now shares its evaluation with $r-1$ others, where $r=2^{n-K}$. Every pair of identical evaluations represents the constant character. Hence, for $d\ge2$, [the subset formula][influence] gives a lower bound at **each** position $z$, for $p=\mathbb E A$,

$$
\operatorname{Inf}^{\le d}_z(A)\ge(r-1)p^2.
$$

At $d=2$ and $K\ge2$ this bound is attained simultaneously for balanced functions by the parity indicator of three distinct fibers. The only nonconstant Fourier term then needs at least three positions. At $n=4,K=2$, the smallest possible maximum influence among balanced Boolean functions is $3/4$.

Thus if all influences are at most $\tau$, every eligible function has mean at most $\sqrt{\tau/(r-1)}$. As soon as this is at most $\varepsilon$, [the numerical stability conclusion][clause] follows for **any** noise on $V$, since a product of two values in $[0,1]$ is at most the first value. The distance clause in the actual theorem rules this out. The [formal balanced witness][balanced] confirms that its true hypothesis admits balanced functions at arbitrarily small thresholds.

## Reproduction and limits

Run `python3 -B fibres.py | diff -u fibres.log -`. The [checker](fibres.py) enumerates every block syndrome and every form in the first construction for $m=2,\ldots,8$, then checks the exact large-parameter arithmetic. The product test uses an even-parity base space on 128 positions, hashing by the 127 quotients by one nonzero direction. A base syndrome of minimum weight $h$ has mean odd count $h(128-h)/127$ by counting pairs across its support. The [log](fibres.log) records checks with $m=3$, $d=2$ on 90 deterministic samples covering all three branches. For the projection test we checked all 65,536 Boolean functions on the 16 check words, including 12,870 balanced ones. The general constructions and implications above are written proofs. We did not generate the enormous base list at $m=53$ or rebuild Lean.

[sse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/tex/expanders.tex#L20-L32
[counts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Definitions.lean#L95-L105
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Walk/Expanders.lean#L48-L63
[influence]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Definitions.lean#L123-L130
[noise]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Walk/Noise.lean#L49-L54
[list]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Statements.lean#L52-L58
[maps]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/tex/test.tex#L5-L11
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Walk/Expanders.lean#L76-L103
[majority]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Walk/Majority.lean#L79-L92
[clause]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Statements.lean#L94-L107
[balanced]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Walk/Examples.lean#L86-L99
