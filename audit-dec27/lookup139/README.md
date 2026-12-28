# Note 139 · How often can a small circuit get the hard language wrong?

**Theorem 1.1 passes.** Its [printed conclusion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/intro.tex#L9-L11) concerns circuits correct on **every** input, with [bounded error for quantum circuits](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/statements.tex#L7-L17). It matters that the probability there is over the circuit's own measurements. For uniform input strings an always-no circuit already answers correctly with probability tending to one.

We tested whether the proof depends on exceptionally rare permutations, even among well-formed inputs. For the **actual** [`lookupParity` language](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Definitions.lean#L46-L61), a stronger conclusion follows from the paper's permutation predictor bound. There is a constant $c>0$ such that at every sufficiently large length, for circuits of at most $n(\log_2 n)^c$ gates,

| Distribution of the input | Consequence |
|---|---|
| Uniform on all strings | The **minimum** error has order $(\log\log n)/\sqrt n$. Always answering no attains that order. |
| Uniform conditioned on passing the header checks | Every circuit makes errors on at least a constant fraction of inputs. For Boolean circuits the best success probability also stays a constant above $1/2$. |
| Uniform conditioned on one of a positive fraction of legal headers | Success is at most $1/2+2^{-\Omega(n/\log n)}$ for each such header, even allowing the final bit to be flipped by an arbitrary function of the addresses. |

The lower bounds cover Boolean circuits and each fixed quantum gate arity, including the [paper's model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Wires.lean#L57-L75). The length threshold and the hard headers may depend on the arity. The distributional results are deductions in this audit, with finite Lean checks. We make no priority claim.

## Read the language literally

Put $p=\lfloor(\log_2 n)/2\rfloor$. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/statements.tex#L33-L40) and [formal parser](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Language/Parts.lean#L11-L30) read a little-endian width $W$ from the first $p$ bits. The width must be a power of two, $W\le p$, and one list per array must fit. The formula for the list count can return one even when the quotient is zero. The separate fit check excludes this case. The [polynomial-time proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Language/PolynomialTime.lean#L49-L62) caps the width before exponentiating and checks the original width against the cap. Thus a huge rejected width requires no huge array.

Let $M=2^W$, $t$ be the largest power of two fitting $3tWM\le n-p$, $P=tM$ the number of positions and $L=PW$ the number of bits **in each array**. All legal widths use the same $L$. Indeed $W M$ is a power of two and [maximality](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Language/Parts.lean#L41-L52) gives $3L\le n-p<6L$. So $L$ is precisely the largest power of two at most $(n-p)/3$. The [layout proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Language/Layout.lean#L62-L96) gives the bit

$$
F(a,Y,Z)=\bigoplus_{i,j}\langle Y_{i,a_{ij}},Z_{ij}\rangle.
$$

There is no permutation check. Repetitions are allowed. For the [upstream worst-case reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Language.lean#L23-L64), restricting to $a_{ij}=\pi_i^{-1}(j)$ gives exactly $\langle\pi Y,Z\rangle$ under the [source convention](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Definitions.lean#L78-L93). This is sufficient for Theorem 1.1. Its [export](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Main.lean#L27-L42) gives a single language and exponent with a length threshold for each fixed arity. The separate [Boolean headline](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Statements.lean#L15-L26) does not exhaust what is proved.

Eventually every power of two up to $p$ fits, since $p+3p2^p\le n$. Exactly $h=1+\lfloor\log_2 p\rfloor$ of the $2^p$ headers are then legal. For fixed $a$, let $D(a)$ count distinct **list and address** pairs used. Averaging the sign $(-1)^F$ over $Z$ gives zero unless every referenced word of $Y$ is zero. Its average over both arrays is therefore $2^{-W D(a)}$. Since $D(a)\ge t$ and $Wt=L/M=\Omega(\sqrt n)$, the always-no error is

$$
\frac{h}{2^{p+1}}\left(1-O(2^{-\Omega(\sqrt n)})\right).
$$

This also explains why the legal inputs must be analyzed separately.

## Turning uniform addresses into a permutation test

Write $v$ for the word length of a **smaller** permutation predictor, $m=2^v$, $v\ge3$. Assume $W\ge2v$. Set $\tau=P/(8m)$, an integer power of two since $M$ is divisible by $m^2$ and $m\ge8$. Suppose [`NoPredictor`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Statements.lean#L44-L58) holds at $\tau,v$, with gate allowance $d^3\tau v m$ and threshold $2^{-\tau m/d}$. It permits **arbitrary fixed labels of exactly $2v$ bits** and takes the absolute value **after averaging the two data arrays, before averaging permutations**. Both details matter.

For a circuit within that allowance, let $c(a)$ be its correlation with the right sign at address array $a$, averaged over independent uniform $Y,Z$, any unused suffix and the circuit's own randomness. We claim

$$
\mathbb E_a |c(a)| \le e^{-P/288}+2^{-P/(8d)}. \tag{1}
$$

### Collect enough positions

Call a position single if its address occurs only once in its own list. Their number $S$ has mean $P(1-1/M)^{M-1}>P/3$. A change to one address changes $S$ by at most two, since only two occupancy counts change. Hence $\Pr[S<P/4]\le e^{-P/288}$ by bounded differences. For an elementary derivation, expose the $P$ independent addresses in order. Each successive conditional-mean increment has conditional mean zero and lies in an interval of length at most two, by coupling the future identically. Its conditional log moment generating function at $\lambda$ is at most $\lambda^2/2$, since its second derivative is a tilted variance bounded by one. Multiply the conditional bounds and take $\lambda=1/12$ for the lower tail at distance $P/12$.

When $S\ge P/4$, bucket the single positions by list and the high $W-2v$ bits of their addresses. Order the buckets lexicographically and the positions within each by index. Form blocks of $m$ within buckets and discard incomplete blocks. There are $P/m^2$ possible buckets and fewer than $P/m$ positions lost, leaving at least $P/8$. Take the first $\tau$ full blocks.

### Shuffle without changing the distribution

Start from any such good base array $a$. In each block independently permute the **address values** among the fixed positions. Every single position stays single. The bucket and the ordered positions in each block stay unchanged. For every fixed tuple $\pi$ of shuffles, the resulting transformation $a\mapsto a^\pi$ is a bijection on the good arrays, with inverse given by inverse shuffles. In particular $a^\pi$ is uniform there if $a$ was. We never condition a uniform random map on being a permutation.

### Make the predictor using only wires and constants

Use the low $2v$ bits of the original addresses in each selected block as its labels. Their permuted values give exactly the varying address bits of $a^\pi$. Hardwire all other address bits. For each block and each original slot $j$,

* put the predictor's word $Y'_j$ in the low $v$ bits of the large $Y$ word at the **original address** of slot $j$,
* put $Z'_j$ in the low $v$ bits of the large $Z$ word at **position** $j$.

The assignments have disjoint destinations and use each input bit once. Freeze all remaining data and suffix bits at independent uniform values $r$. For fixed $a,r$ this is one predictor, with wiring independent of $\pi$. Boolean circuits can fix and permute wires freely. In the [fixed-register quantum model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Definitions.lean#L23-L37), rename the input sites and place the constant basis bits beside the old advice, relabeling gate supports and measured sites. No quantum input is duplicated and no gate is needed. The same applies to the paper's classical input wires.

At slot $j$ the low lanes now contribute $\langle Y'_{\pi^{-1}(j)},Z'_j\rangle$. A selected address occurs nowhere else in its list, so no unselected position reads any variable $Y'$ bit. The remaining parity $b(a,r,\pi)$ is independent of $Y',Z'$. It **can** depend on $\pi$. This is why a proof using only signed correlation averaged over permutations would be insufficient.

Let $e_r(\pi)$ denote the predictor's signed correlation with the small permuted parity, averaging its data and measurements. Uniformity of the variable and frozen bits gives

$$
c(a^\pi)=\mathbb E_r (-1)^{b(a,r,\pi)}e_r(\pi),\qquad
\mathbb E_\pi |c(a^\pi)|\le\mathbb E_r\mathbb E_\pi |e_r(\pi)|\le 2^{-P/(8d)}.
$$

Average over the good base arrays and apply the bijection above. Bad arrays cost at most their probability, proving (1). The absolute value also pays for any address-dependent final flip.

## How many headers are hard?

Apply [Theorem 7.4](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/statements.tex#L20-L29) at $p'=\lfloor p^{1/3}\rfloor$, using [the proved Lean result](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Main.lean#L25-L33) with $K=3$. It gives some $\delta>0$ and, for each sufficiently large length, powers of two

$$
(p')^\delta\le d\le v\le p'
$$

that work for **every** power-of-two list count. Take all $W=2v,4v,\ldots,dv$. These are legal because $dv\le p$. There are $\log_2 d$ of them, a positive fraction of $h$. For each,

$$
d^3\tau v m=\frac{d^3 L v}{8W}\ge\frac{d^2 L}{8}=\Omega(n(\log n)^{2\delta/3}).
$$

Thus $c=\delta/2$ suffices eventually. Also $P=L/W=\Omega(n/\log n)$. Since $Wd\le vd^2\le (p')^3\le p$, the same lower bound holds for $P/d$. Consequently (1) gives the stated exponentially small advantage. Averaging their errors gives a constant lower bound on error over legal headers and a lower bound of order $h/2^p$ on raw error.

A positive fraction of legal headers is easy for Boolean circuits at this same budget. For each $W\le(\log_2 n)^{c/4}$, process every list by sorting the $M$ table records and $M$ queries together by address, with the table record before equal queries. A bitonic sorting network has $O(MW^2)$ comparators by its doubling recursion, each costing $O(W)$ gates on these records. Scan in order, retaining the last table word, and accumulate the query inner products. The total cost per width is $O(LW^2)$. Even computing all these widths separately and selecting by header fits the budget. They form a positive fraction of the legal headers. Answering no on the others succeeds at least half the time there by the bias calculation above. This proves the other side of the conditional claim.

## Reproduction and limits

Run `sh replay.sh` here with Lean 4.34.1 via Elan and Python 3. The [runner](replay.sh) checks [21 dependency reports](expected.log) and the [independent finite tests](check.log).

* [Slots.lean](Slots.lean) checks invariance of the singleton mask and high-bit buckets, the selected and unselected word reads, and splitting a parity into two contributions.
* [Absolute.lean](Absolute.lean) checks the frozen-sign averaging inequality and the permutation transfer for finite lists with common-denominator integer scores. The displayed triangle inequality gives the same step directly over real scores.
* [Budget.lean](Budget.lean) checks the packing, uniqueness of the common payload, width and gate arithmetic. [check.py](check.py) tests the parser, bias, inverse shuffles and parity identities, including all data assignments in a small block test by comparing the coefficients of $Z$.

These independent Std checks do not rebuild the upstream proofs. The concentration bound, asymptotics, circuit transformations, application of Theorem 7.4 and interpretation of the source are written arguments. [A separate construction](Balanced.md) shows how the same argument gives a balanced language without conditioning on a header.
