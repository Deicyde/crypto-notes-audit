# Note 146 · The two circuit models and a stronger depth bound

**Verdict.** I found no main-theorem discrepancy. The [earlier review][prior] checked when the preprocessing statement has any witnesses. The new check gives a stronger consequence of the paper’s rigidity theorem. For exact inner product on two $n$-bit strings after arbitrary local preprocessing, every circuit with $s$ AND/OR gates, free negations and depth at most $h\ge2$ satisfies

$$
\boxed{\log_2(2s)\ \ge\ n^{1/(2h-2)}/33000.}
$$

This holds simultaneously for all $h$ and all $n\ge1$. [Corollary 1.4][cor] gives the exponent $1/(2h+2)$ for fixed $h$. At polynomial size the minimum depth therefore has order $\log n/\log\log n$, with an upper construction below.

## Checking the change in exponent

The [formal hypothesis][definition] allows local preprocessing and [signed conjunctions][basis]. There is no parity or MOD gate. The [upstream proof][communication] uses an approximation theorem that also handles MOD 3. Only the conjunction case is needed here. A constant or one party's bit cannot equal inner product for $n\ge1$, so the output is a gate and $s\ge1$.

1. **Bottom gates can be exact.** At each gate bundle all its direct local literals, including constants, into a single rectangle bit $u_g(x)v_g(y)$, using one for an empty conjunction. There are at most $s$ such bits regardless of the lengths of the local outputs. Each bottom gate is one bit or its complement. This also accounts for direct wires into later gates.
2. **The output needs fewer tests.** Put $r=\lceil\log_2(s+1)\rceil$. At each other gate let $z$ be the vector of violated literals, including the bundled condition. Over $\mathbb F_3$, approximate the conjunction by $\prod_{\ell=1}^t(1-(a_\ell\cdot z)^2)$ with independent uniform vectors $a_\ell$. Complement if required. This [test][test] is Boolean, exact when $z=0$ and wrong otherwise with probability $3^{-t}$. Use $165+r$ tests per internal gate and just $165$ at the unique output. At each fixed input a first error must be a failure on a gate's true inputs. The union bound gives error at most
   $s\,3^{-165-r}+3^{-165}\le2\cdot3^{-165}<(2^{-256}/3)/4$.
   Averaging fixes one polynomial with at most this fraction of errors on uniform pairs.
3. **Rank.** Along each [gate path][gates] there are at most $h-2$ intermediate degree multipliers, after the exact first layer and before the output. Thus the polynomial $P$ has degree at most $D=330(330+2r)^{h-2}$ in the rectangle bits. Shorter paths and a bottom output also fit. In $\mathbb F_3$, $1+P$ gives the desired signs wherever $P$ is correct. Each monomial has rank at most one, so [its matrix has rank][rank] at most $(s+1)^D\le2^{rD}$.
4. **All lengths.** The [all-length rigidity lemma][rigid] uses exactly the [error budget][error] above and gives $\sqrt n\le100rD$. Since $330+2r\le332r$ and $1\le r\le\log_2(2s)$, this is at most $(33000r)^{h-1}$. The lemma handles small and odd $n$ internally.

This strengthens the exact AND/OR size bound. The [class separation][classes] already follows from the published bound.

## Checks on both ends of the depth range

**Depth two.** For $n\ge2$ write $N=2^n$. By complementing if needed, the output is a union for either the zeros or the ones. Delete the zero row and column. No remaining row or column is monochromatic, so no nonempty local strip or complemented rectangle can contribute. At most $s-1$ rectangles remain. A zero rectangle with row span of dimension $d$ has at most $(2^d-1)(2^{n-d}-1)$ entries by orthogonality. A one rectangle has at most $2^{d-1}2^{n-d}$ entries, because fixing a column confines the rows to an affine half of their span, and column differences annihilate that span. The two target counts are $(N-1)(N/2-1)$ and $(N-1)N/2$. Dividing by the respective maximal areas gives $s\ge N/2$ and exact minima $4,8$ at $n=2,3$ using the [known upper construction][prior].

**Growing depth.** For $n\ge2$, group coordinates in blocks of at most $b\ge2$. For each possible vector $u$ in a block and bit $c$, form the AND of Alice's equality to $u$ and Bob's test that the block product with $u$ equals $c$. Retain these terms for both answers. Combine up to $b$ children by one AND per pattern of child answers, requiring every term for the opposite child answers to be false. Group these new terms by the parity of the pattern. Each round adds one layer, with only one final OR. Size and local bit counts are $O(n2^b)$ and depth is $1+\lceil\log_b n\rceil$. Taking $b=\lceil\log_2 n\rceil$ for $n\ge4$ gives depth at most $(1+o(1))\log_2 n/\log_2\log_2 n$. For any polynomial size, the boxed inequality gives depth at least $(1/2-o(1))\log_2 n/\log_2\log_2 n$.

## Separate check of the real threshold theorem

[Theorem 1.1][threshold] counts the output gate, allows direct inputs there and measures agreement on [uniform pairs][definition]. In [Lean][trade], one constant works in the tradeoff for all $n\ge1$ and $\alpha>0$. For the asymptotic size bound the positive advantage is fixed first. The [finite-support convention][signlean] for [Theorem 10.1][sign] costs nothing. Group a random matrix by its finitely many sign patterns and keep one admissible representative per positive-mass pattern with the same mass. Every sign probability is unchanged. The [formal tradeoff proof][thresholdproof] uses a [version valid also for odd lengths][alln].

For an independent check, put $N=2^n$ and let $\alpha_1$ be the best advantage over $1/2$ of one real threshold gate. Then

$$
\frac{1}{(4n+2)\sqrt N}\le\alpha_1\le\frac{n+1}{\sqrt N}.
$$

Sort Bob's strings by their weighted sum. Each row predicts zero on a prefix, including when scores tie. Write $S_x$ for the Walsh row sum over that prefix. Advantage is $(\sum_x S_x-N/2)/N^2$. Each prefix splits into at most $n+1$ aligned dyadic blocks. For each block $I$, Walsh orthogonality gives $\sum_x(\sum_{y\in I}H_{xy})^2=N|I|$. Summing over the $n+1$ levels and applying Cauchy–Schwarz twice gives $\sum_x S_x\le(n+1)N^{3/2}$. Thus one gate cannot reach 51% for $n\ge23$.

Conversely the signed counts by total Hamming weight are the coefficients of $(1+2z-z^2)^n$. At $z=i$ its absolute value is $N^{3/2}$, so some coefficient has magnitude at least $N^{3/2}/(2n+1)$. The signed agreement totals (correct minus incorrect) of consecutive equal-weight cutoffs differ by twice that coefficient. One cutoff or its complement achieves the lower bound.

[Run the finite checks](checks.py) with <code>python3 -B checks.py</code> and compare [the output](checks.log). These arguments are independent mathematical checks. The stronger depth bound assumes the upstream rigidity result. This pass did not rebuild Lean or reprove the tensor-network argument.

[prior]: https://github.com/Deicyde/crypto-notes-audit/blob/8375d8fff647d6d024afef4bb4a9029d790757dd/circuit-inputs/Hierarchy.md#L17-L35
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/tex/intro.tex#L45-L55
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/Definitions.lean#L20-L67
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L105-L123
[communication]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/Communication.lean#L20-L60
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Boolean/Smolensky.lean#L78-L99
[gates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L16-L59
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/LowRank.lean#L104-L112
[rigid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/Rigidity.lean#L20-L37
[error]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/Parameters.lean#L16-L21
[classes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/Communication.lean#L80-L97
[threshold]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/tex/intro.tex#L5-L19
[trade]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/Statements.lean#L24-L36
[sign]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/tex/threshold.tex#L3-L10
[thresholdproof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/Circuits.lean#L70-L101
[alln]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/SignRank.lean#L45-L55
[signlean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/Statements.lean#L120-L129
