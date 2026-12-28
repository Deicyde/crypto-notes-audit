# Note 151 · Does passing from a formula to parity leaves lose a logarithm?

**No.** The [paper][theorem] needs control of the coefficients. The degree-only estimate in the paper would lose more than the entire gain in Theorem 1.2. For the construction used by Lean, we obtained stronger bounds by hand. With $m$ literal occurrences it gives polynomial weight at most $2^{51\sqrt m}$ and, after substituting the parities, spectral norm at most $2^{30\sqrt m}$. Both exponents improve on the published constant 55.

## Why the distinction matters

On two bits take $f=(x\oplus y)\lor y$. This is OR and jumps between weights zero and two. Two parity leaves are optimal. One leaf, even with constants, would make the answer affine, which cannot have exactly three accepting inputs.

For this formula a [walk][walk] from the actual construction gives a polynomial with 63 nonzero coefficients, degree 17 and weight between 21 and 22. Its values are all strictly below one. Yet the sum of the absolute values of the normalized Fourier coefficients after substitution is

$$
\frac{78255220954883417}{74326698686168289}>1.05.
$$

Thus even the largest value on the cube would underestimate the spectral norm. The [upstream proof][upper] uses the sum of absolute coefficients of an approximating polynomial, which is sufficient. We can also bound the norm directly.

## Checking the reflection

Use the specific witnesses of the [formula induction][induction]. At a gate, the smaller construction is [detached][detach] before the join. Its closed blocks stay separate in the fixed reflection $R$. Only one new coordinate takes its place. Thus, up to permutation, each block starts from one edge, appends one edge at a time, and [closes][loop] with a final edge.

Each active block has a positive unit flow vector $v$. When a coordinate is appended, the [join][join] adds a signed outer product of $(s v,-c)$ with itself and replaces the flow by $(c v,s)$, with $c,s>0$. Closing adds the outer product of the final flow with itself. For each column $j$, its entries above the diagonal are proportional to the prefix of the final flow. This holds at insertion, and every later outer product adds a multiple of that same prefix. Hence $R_{ij}=a_i b_j$ for $i<j$ with $a$ the final flow.

The block is orthogonal. Write $A_i=\sum_{l\le i}a_l^2$ and $B_j=\sum_{l\ge j}b_l^2$. Every corner with row indices less than $j$ and columns from $j$ onward has norm $\sqrt{A_{j-1}B_j}\le1$. In the [paper's triangular estimate][tri] the corresponding bound is $1/2$ for a projection. For the reflection, if $H$ is the strictly upper part of the entrywise absolute matrix, the same weighted Cauchy–Schwarz argument gives

$$
\|H^T x\|_2^2
\le 2\sum_i x_i^2\sqrt{A_i}\sum_{j>i} b_j^2\sqrt{A_{j-1}}
\le 4\sum_i x_i^2\sqrt{A_iB_{i+1}}
\le 4\|x\|_2^2 .
$$

The sums over $i$ on the right omit the final index. For the first inequality telescope $a_l^2/\sqrt{A_l}$ up to $j-1$. For the second, use $\sqrt{A_{j-1}}\le1/\sqrt{B_j}$ when $b_j\ne0$ and telescope backwards. Since the block is symmetric, its lower part costs at most two as well. The diagonal costs at most one, so $\|\,|R|\,\|\le5$. This argument uses the actual sequence of joins and detachments. The [abstract walk interface][interface] only promises nine.

## Counting coefficients before and after substitution

Write $D=2\Pi-I$ for the [input reflection][reader]. Its concrete blocks are single entries $2z_i-1$, fixed ones and swaps of two coordinates. The last case follows by reflecting in the line of equal coordinates. For $U=DR$ and the unit start vector $e$, the [squared length of the average][average] of the first $d+1$ states is the average over ordered pairs $(k,l)$ of $e^T U^{|k-l|}e$. This identity holds on Boolean inputs by orthogonality. It avoids doubling the degree by squaring a formal polynomial.

* Before substitution, take the vector of coefficient weights of the entries of a state. Multiplication by $R$ bounds the new vector entrywise by $|R|$ times the old one, so its Euclidean length grows by at most five. Applying $D$ costs a factor of at most three and adds at most one degree. Taking the inner product with $e$ and averaging gives degree at most $d$ and weight at most $15^d$.
* After substitution, instead take the vector of Fourier norms. A signed parity replaces $2z_i-1$ by a character up to sign. Multiplication by it permutes Fourier coefficients up to signs. This remains true for an empty parity, a repeated parity or its complement. Thus $D$ costs nothing and the spectral norm is at most $5^d$. This does not bound polynomial degree in the original bits.

The [same witnesses and error analysis][error] allow $d=\lfloor12.9\sqrt m\rfloor$. Now $12.9^2<207$, $15^{129}<2^{510}$ and $5^{129}<2^{300}$. Constant functions, including size zero, use constant polynomials. This proves the two estimates without the [coefficient recurrence][recurrence]. It retains the network witnesses. The [middle jump comparison][jump] therefore still gives the quadratic bound used under [random restriction][restriction] and in the [majority conclusion][final].

## Exact reproduction

[Python](norm.py) uses the [witness angles][angles] with squared cosines $1/2$ for detaching the right leaf, $1/4$ for joining and $1/9$ for closing. On the left leaf, replacement edge and root return, $R=I-2vv^T$ with $v=(\sqrt2,\sqrt6,-1)/3$. The detached block swaps the right leaf and its return. In coordinates scaled by $(\sqrt2,\sqrt6,1,\sqrt6,\sqrt6)$ every calculation is rational. The checker compares the symbolic polynomial to the direct 19-state average on all four inputs. The smallest accepting value exceeds $2/3$ by less than 0.00018. It checks all 64 ordered pairs of affine substitutions. Run `python3 -I -B norm.py | diff -u norm.log -` for the [log](norm.log). This finite check does not rebuild Lean.

[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/parity.tex#L68-L74
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Approximation/Walk.lean#L85-L112
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityLeaves/SpectralNorm.lean#L62-L84
[induction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Approximation.lean#L63-L85
[detach]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Approximation/Gadgets.lean#L142-L184
[loop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Approximation/Networks.lean#L104-L135
[join]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Approximation/Networks.lean#L52-L86
[tri]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/approx.tex#L9-L20
[interface]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Approximation/Walk.lean#L69-L77
[reader]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Approximation/Readers.lean#L29-L79
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Approximation/Walk.lean#L178-L195
[error]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Approximation.lean#L93-L137
[recurrence]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Approximation/Walk.lean#L154-L177
[jump]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityLeaves.lean#L58-L78
[restriction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions/Survival.lean#L28-L44
[final]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions.lean#L135-L141
[angles]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Approximation/Gadgets.lean#L78-L117
