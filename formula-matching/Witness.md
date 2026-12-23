# Note 154 — where the perturbation witness actually fails

**Findings #7 and #39 do not undermine Theorem 1.1.** The [theorem in the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/intro.tex#L16-L18) and the [formal specification](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Statements.lean#L18-L27) both require even order. The [short overview](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/README.md#L5-L7) needs this qualification. For odd order there are no perfect matchings. An affine constraint fixing a one-by-one matrix to −1 gives an empty feasible set.

The [printed remark](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L169-L171) concerns nonnegative matrices. The [formal predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Statements.lean#L59-L65) also accepts signed inputs. This affects every admissible size, including cases where the numerical lower bound exceeds $2^{27464}$. It creates no loophole for a nonnegative matrix. In fact, the proof tolerates substantially more error than advertised.

## Why the negative example cannot reach the main theorem

Let $v,d,h,L$ satisfy [all of Theorem 5.4](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L41-L47), and put $n=v(d+2L)$. The [matching construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L84-L97) uses one edge for each base edge, with distinct ports even for parallel edges, and pairs the other $2L$ vertices of each gadget internally. Every singleton cut meets this perfect matching exactly once. Decreasing just that entry of the zero-shift slack by any positive allowed amount produces a negative entry. Such a matrix admits no PSD factorization since $\operatorname{tr}(XX^\top YY^\top)=\|X^\top Y\|_F^2$. The universal [lower-bound predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Definitions.lean#L45-L51) then holds at every proposed size.

Conversely, a finite nonnegative matrix always has a [diagonal factorization](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Sanity.lean#L137-L150). Thus adding nonnegativity to the statement gives an equivalent universal claim. And the [main dependency](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Matching.lean#L18-L30) uses `gadgetGraph_bound` at a uniform shift. It is a [sibling of the perturbation theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Matching/Rank.lean#L63-L108), instantiated at **zero error**. The [transfer to perfect matching](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Matching.lean#L58-L77) then sets the shift to zero.

## Exact worst error for the original witness

Write $c=|\delta(U)\cap M|$. It is odd for every row and column. Let $P$ denote the [paper's pseudo-expectation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L67-L78), with the same [cutoff in Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Matching/Tseitin.lean#L38-L59). For each encoded column, average a perturbed matrix over the rows encoding the edge assignment $z$. Denote the result by $f(z)$. If the entrywise error from $c-1$ is at most $\theta\in[0,1]$, then the exact maximum is

$$
\max P f=-1+\theta A_v,\qquad
A_v=\sum_{s=0}^{\lfloor(v-1)/2\rfloor}\binom{2s}{s}2^{-s}.
$$

**The same matrix attains this maximum for every encoded column**, even when nonnegativity is required. Take

$$
S_\theta(U,M)=c-1+\theta(-1)^{(c-1)/2}.
$$

It is strictly positive for $\theta>0$ in this range. The error is positive wherever the slack is zero. For example, on the four-node base graph from #39, $A_4=2$. At the printed radius $1/8$ the largest possible value is $-3/4$. It first reaches zero at $1/2$.

To prove the formula, let $w$ be the set of violated nodes and $j=|w|$. Under uniform edge bits $w$ is uniform over odd subsets. Each edge toggles two endpoints, and paths in the connected graph generate every pair of toggles. All fibers of this affine map have equal size. Put $t=\lfloor(v-1)/2\rfloor$. By the [Fourier definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Grigoriev.lean#L115-L119), $Pf$ is the uniform expectation of $f(z)W(j)$, with

$$
W(j)=\sum_{|T|\le t}(-1)^{|T\cap w|}
=[x^t]\,(1-x)^{j-1}(1+x)^{v-j}.
$$

The last equality sums coefficients up to $t$ by dividing by $1-x$. For $j=2s+1$, count pairs of subsets of sizes $2s,t$ in a universe of size $v-1$, weighted by the sign of the intersection parity. Summing in the two orders gives

$$
\binom{v-1}{2s}W(2s+1)=
\binom{v-1}{t}[x^{2s}]\,(1-x^2)^t(1+x)^{v-1-2t}
=\binom{v-1}{t}(-1)^s\binom ts .
$$

Thus the sign is exactly $(-1)^s$. The [embedding identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Matching/Embedding.lean#L209-L216) gives $c=j$ on every row in the encoding support. This proves joint attainability of the absolute-error bound $\theta\mathbb E|W|$ with the displayed matrix. To evaluate the norm, the last identity gives

$$
\mathbb E|W|=\frac{v\binom{v-1}{t}}{2^{v-1}}\int_0^1(1+x^2)^t\,dx.
$$

The prefactor agrees for $v=2t+1,2t+2$. Integrating the derivative of $x(1+x^2)^t$ gives $(2t+1)I_t=2^t+2t I_{t-1}$ for the integral, with $I_0=1$. Substitution yields $A_v$ above.

## The witness can fail on a matrix of enormous rank

At $\theta=1/A_v$ the original witness gives zero. This does **not** produce a small factorization. Reserve one internal pair per gadget, keep all cross-gadget edges fixed and form $m=v\lfloor(L-1)/2\rfloor$ disjoint four-vertex blocks from the remaining internal vertices. Pair any leftovers. In each block $a,b,c',d'$ use matching $ab,c'd'$ or $ac',bd'$ according to a column bit $y_i$. A row contains one endpoint of one reserved pair, and includes $a,b$ in exactly the blocks whose row bit $x_i$ is one. Then $c=1+2x\cdot y$ and the rectangle is

$$
2x\cdot y+\theta(-1)^{x\cdot y},\qquad x,y\in\{0,1\}^m.
$$

At zero error this rectangle has a diagonal PSD factorization of size $m$. At every nonzero error in this construction, its ordinary rank is at least $2^m-m$ because the Walsh rows are orthogonal and the dot-product term has rank at most $m$. A size-$r$ PSD factorization has ordinary rank at most $r(r+1)/2\le r^2$ for $r\ge1$. So the perturbed matrix has PSD rank at least $\sqrt{2^m-m}$. This compares a particular rectangle before and after perturbing. It does not assert a rank increase for the full matrix.

## A stronger certificate under exactly the same assumptions

Replace the original cutoff $t$ by $t_0=\max(1,\lfloor v/8\rfloor)$ in the Fourier sum. All moments used for low-degree positivity are unchanged. Indeed, if $|S|\le 2k$ with $k=d\lfloor hv/(16d)\rfloor$ and $S=\delta(T)$ for a retained original representative, then $h|T|\le 2k\le hv/8$. The new cutoff also retains singleton moments, so the expected number of violations remains zero. Character values still have absolute value at most one. These are the [conditions used for lifting](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Lifting.lean#L27-L44).

There are $B=\sum_{i=0}^{t_0}\binom vi$ distinct retained characters by connectivity. The [same Parseval argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Grigoriev.lean#L196-L209) now bounds the error by $\sqrt B\,\theta$. Hence **every nonnegative matrix with error at most $1/(2\sqrt B)$ has PSD rank at least $4^v/(2n)$**. Its entries are at most $n$ and the encoded averages retain margin $1/2$, as required in the [rank argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Matching/Rank.lean#L79-L98). For $v\ge8$, $B\le 7^{v/8}(8/7)^v$ by weighting the binomial sum by $(1/7)^i$. This gives an exponential improvement in the guaranteed radius.

For a concrete nontrivial instance use the [formal expander family](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Graphs/Expanders.lean#L18-L44) with $q=128$, $v=32768$, $d=8$, $h=7/20$, $L=144\cdot 2^{38047}$. Here $64d(3d+2)/h=266240/7<38035$, so $L$ clears the full threshold. The floor of $\log_2(4^v/(2n))$ is 27464. The printed half-margin radius is $2^{-16385}$, the exact original witness permits $2^{-16378}$, and the truncated estimate permits $2^{-8904}$. The last improves the printed radius by a factor of $2^{7481}$.

[Run the exact checks](witness154.py) with `python3 witness154.py` and compare [the log](witness154.log). The script enumerates all edge bits for the four-node example, tests the syndrome identity and matching switches separately, and checks the large parameters with integers. It uses the cited expander theorem and never allocates the huge gadget. These extensions are mathematical arguments with finite arithmetic checks. They are not new Lean theorems.

See [the affine-row threshold](Affine.md) and [the unrestricted error criterion](Errors.md) for what happens beyond this proof technique.
