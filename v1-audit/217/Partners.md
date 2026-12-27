# Note 217 · Can two exceptional outcomes share a partner?

**No collision occurs in Theorem 1.1.** The [paper][paper] and [Lean][pick] break ties the same way. We found a full cover where every positive exponent vector is exceptional in one direction, and 27,864 vectors have multiple best choices. The tie rule is what keeps the counting argument valid here.

## An all-exceptional test of Lemma 3.2

On the three-dimensional cube use the five forms

$$
 1-4x,\quad 2-8x,\quad 9-8x,\quad 1-2y,\quad 1-2z.
$$

The [formal family][statement] permits repeated planes. The first two coincide geometrically. No form vanishes at a vertex, and every edge has a strict cut. The [specified coins][coins] have upper exponent nine.

For direction $x$ write $p$ for the fraction of total squared weight of $P_k$ at $x=0$. Divide the squared scores $w_g^2\|P_{k-e_g}\|^2$ by $\|P_k\|^2$. For the first plane the ratio is $16p+(16/9)(1-p)$. For the third it is $(64/81)p+64(1-p)$. If $p\ge1/2$ the first reaches eight, otherwise the third does. Thus **every** positive vector is in the [exceptional set][bad]. The proof cannot ignore these outcomes as rare.

The first two planes maximize the score jointly at both $(2,1,3,1,1)$ and $(1,2,3,1,1)$. Lowering the first exponent in the first vector and the second in the second vector would send both to $(1,1,3,1,1)$. The prescribed least index lowers the first in both, giving distinct partners.

In general a collision from two indices $g<h$ would give the same midpoint $q$. Comparing the selected scores against the crossed choices gives

$$
 \|P_{q+e_g-e_h}\|\,\|P_{q+e_h-e_g}\| < \|P_q\|^2.
$$

The [strict inequality][strict] comes from preferring $h$ over the earlier $g$ for the second vector. The weights can be cancelled since both selected scores are positive. Both crossed exponent vectors exist by positivity of the original vectors. Their products multiply pointwise to $P_q^2$, contradicting Cauchy–Schwarz. Even without the tie rule, equality would require the absolute values of the forms divided by their respective slope magnitudes to agree everywhere. Indeed both score comparisons and Cauchy–Schwarz must be equalities, with all factors nonzero. Write the normalized forms after division by their signed slopes as $x_i+u$ and $x_i+v$. Equality of their squares at both values of $x_i$ gives $1+2u=1+2v$. Equality on the cube determines these affine forms, so their hyperplanes coincide. This explains why repetitions matter.

On the example we checked all 59,049 positive vectors, every chosen partner's required influence of at least $4/7$, and the factor-two probability comparison.

## Does finding 75 hide a loss in the last step?

The [proof][sum] bounds the sum of [actual influences][inf] by four times the exponent sum. [Finding 75](README.md) raises the possibility that actual influences always cost only $O(m)$, even when the formal degree is much larger. The following family rules this out for the very same experiment, for every [admissible law][law].

Let $m\ge4$, $r=\lfloor\log_2 m\rfloor$, and use $m$ disjoint blocks of $r$ bits. On each block put one plane with form $4\sum x_i-2r+1$. These distinct planes all slice edges and avoid vertices. For exponent $k_g>r$, flipping any bit in this block changes the magnitude of the form by at least two, since its values differ by four and are odd. The larger magnitude is at most $2r+1$. Hence the ratio of smaller to larger product magnitude is at most $(1-2/(2r+1))^{r+1}<1/2$. For product values $a,b$ at the endpoints this implies $2(a-b)^2\ge(2/5)(a^2+b^2)$. Each direction of that block has influence at least $2/5$.

On the event of all exponents positive the [lowering argument][lower] bounds the expected number of exponents at most $r$, **before renormalizing**, by $2^{r+1}/64$. Consequently

$$
 \mathbb E\!\left[\mathbf1_{\{k>0\}}\sum_i\mathrm{Inf}_i(P_k)\right]
 \ge \frac25 r\left(\frac{63m}{64}-\frac{2^{r+1}}{64}\right)
 \ge \frac{61}{160}mr .
$$

This checks the cost of that specific step in part (a). The block family leaves edges unsliced. It gives no logarithmic lower bound on the minimum number of sliced edges at a vertex or on the size of a full cover.

Run the [exact checker](partners.py) and compare the [log](partners.log). The block check groups vertices by weight on one block and factors out the others for the paper's independent coins. The all-law argument is a written proof. We did not rebuild Lean.

~~~sh
python3 -B partners.py | diff -u partners.log -
~~~

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L55-L69
[pick]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing/SmallSpread.lean#L48-L58
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Statements.lean#L11-L18
[coins]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L16-L24
[bad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L29-L32
[strict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing/SmallSpread.lean#L68-L92
[sum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing.lean#L23-L48
[inf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing/Influence.lean#L20-L25
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Definitions.lean#L71-L81
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/logarithm.tex#L9-L15
