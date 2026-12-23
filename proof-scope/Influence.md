# Note 217 · Same cuts, different proof costs

Two descriptions of the same cuts can give very different estimates in the proof. We construct families of $2r$ hyperplanes with the same **sign at every vertex for each matched pair of forms**. They therefore agree on every sliced edge and its multiplicity. The minimum number of sliced edges at a vertex is exactly $r$ in both families.

Yet one description has expected total influence of order $r\log r$ for **every** admissible exponent distribution. The other has expected total influence of order at most $r$ under the very same coin tosses used in the paper. In both descriptions the experiment itself, conditioned on positive exponents, finds a vertex with at most $r+1+r/\log_2 r$ sliced edges on average.

This identifies a loss in the proof, even before it bounds influence by polynomial degree. It does not settle [the open question about slicing every edge](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/logarithm.tex#L1-L9). These families leave edges unsliced.

## Which degree is certified?

The [Lean definitions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Definitions.lean#L69-L84) call $K=\sum_g k_g$ the degree of the product $P=\prod_g\ell_g^{k_g}$ for purposes of expectation. This equals the formal total degree when every linear part is nonzero, since the product of the leading forms is nonzero over the reals. It always bounds the degree from above.

There is a literal exception in the formal domain. The [type of hyperplanes](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Definitions.lean#L23-L34) explicitly permits a zero normal. Take every form to be the constant 1. With the [paper's exponent law](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L14-L25), the formal product has degree zero for every draw, while the [quantity Lean lower-bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Statements.lean#L67-L80) grows at least as $(61/64)m\log_2 m$. The latter definition takes no forms as arguments. The equality in the comment therefore needs a qualification. The theorem statements and their use of an upper bound are sound.

Even proper forms can give a much lower degree on the cube. For example, $(2x_1-1)^{2a}$ has formal degree $2a$ and is identically 1 on the cube. The stronger test below uses the exact Fourier quantity in the proof, so neither of these shortcuts explains the gap.

## The comparison to be tested

Write $x^{(i)}$ for the vertex with bit $i$ flipped. The [normalized influence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing/Influence.lean#L19-L33) is

$$
I_i(P)=\frac{\sum_x(P(x)-P(x^{(i)}))^2}{\sum_xP(x)^2}.
$$

The [formal calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing.lean#L23-L43) bounds the expected number of sliced incident edges, counting only draws with all exponents positive, by $12\,\mathbb E\sum_i I_i(P)$ and then by $48\,\mathbb E K$. Given the exponents, it samples vertices with weights $P^2$. The two inequalities can lose different amounts.

## Paired families

Take odd $L\ge3$, $r=2^L$. Use one shared sign $s$, a sign $b_g$ per group $g=1,\ldots,r$, and $L$ private signs $t_{gj}$ per group. Each sign is $2x-1$ for a distinct input bit. Set $T_g=\sum_j t_{gj}$. The two forms in each group are

$$
A_g=s+b_g+\alpha T_g,\qquad B_g=b_g.
$$

Use $\alpha=1/L$ in the first description and $\alpha=1/L^3$ in the second. When $s=b_g$ the sign of $A_g$ is $s$. Otherwise it is the sign of $T_g$, which is odd. No form vanishes at any vertex.

* The $B_g$ slice the $r$ edges in the $b_g$ directions at every vertex. At the all-plus vertex no other direction is sliced. This proves the exact minimum.
* Every $B_g$ slices an edge alone at the all-plus vertex. Every $A_g$ has a private cut in each of its tail directions by taking $b_g=-s$ and balancing the other $L-1$ tail signs.
* With $s=b_g=+1$ for all $g$, flipping $s$ changes precisely the $A_g$ with $T_g<0$. All $2^r$ subsets occur. Thus the example includes multiple slicing even at its maximum possible multiplicity in that direction.

## The actual experiment costs at most $r+1+r/L$

Fix a draw, let $k_g$ denote the exponent of $A_g$, and fix $s$ and the signs outside group $g$. The $B_g$ factor has absolute value 1. The weights for $(b_g,t_{g1},\ldots,t_{gL})$ are proportional to $|A_g|^{2k_g}$.

A tail edge can be sliced only when $b_g=-s$ and $|T_g|=1$. For each such assignment the corresponding one with $b_g=s$ has magnitude at least $2-\alpha L\ge1$ in $A_g$, compared with $\alpha$ on the first. The pairing is injective. For positive $k_g$ the probability of this event is at most $\alpha^{2k_g}\le L^{-2}$. Summing over $rL$ tail directions and adding the $r+1$ other directions proves the claimed bound for every all-positive draw.

## Influence for the first description

On an unordered edge with endpoint values $u,v$ the normalized contribution, averaged with weight $u^2+v^2$, is $2(u-v)^2/(u^2+v^2)$. Fix a tail direction in group $g$. The pairs with $b_g=s$ carry at least half the weight because their $|A_g|$ is at least 1 and the others have $|A_g|\le1$.

On those pairs the two $A_g$ values have the same sign, differ in magnitude by $2/L$, and have magnitude at most 3. If $k_g\ge L$, the ratio of the smaller to the larger absolute product value is at most

$$
(1-2/(3L))^L\le e^{-2/3}<3/5.
$$

Thus the normalized contribution is at least $2(1-3/5)^2/(1+(3/5)^2)=4/17$. The whole direction contributes at least $2/17$.

The [one-zero estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/logarithm.tex#L11-L15) applies to these $r$ coordinates even with dependent exponents on all $2r$ forms. On all-positive draws the expected count of $k_g<L$, **without dividing by the probability of the event**, is at most $(2^L-2)/64$. Indeed each one-zero boundary point supports positive masses at heights $1$ through $L-1$ with total at most $2+4+\cdots+2^{L-1}$ times its own mass. The boundary sets are disjoint. Hence the unconditioned expected count of large $k_g$ on those draws is at least $63r/64-(r-2)/64\ge31r/32$. It follows that

$$
\mathbb E\sum_i I_i(P)\ge\frac{31}{272}rL.
$$

The matching order upper bound follows from $I_i\le4$ and the dimension $1+r+rL$.

## Influence for the second description

Now $\alpha=L^{-3}$. On a tail edge with $b_g=s$, the endpoint magnitudes of $A_g$ are at least 1 and differ by $2/L^3$. The relative change of the powered value is at most $\min(1,2k_g/L^3)$ by the geometric sum identity. Thus the normalized contribution is at most $4k_g/L^3$.

For $k_g\ge1$, all pairs with $b_g=-s$ together have weight fraction at most $(L^{-2}/(2-L^{-2}))^{2k_g}\le L^{-4}$ by matching with $b_g=s$. Their normalized contributions are at most 4. For $k_g=0$ the tail direction contributes zero. Consequently

$$
\mathbb E\sum_i I_i(P)\le4(r+1)+4\mathbb E K/L^2+4r/L^3.
$$

For the paper's law $K\le 2r(L+7)$, giving the linear bound. Thus one can lose an entire logarithm by passing from the sampling event to the exact influence, while preserving the full sign table and every incidence. This rules out a uniform linear bound on that intermediate quantity for arbitrary given representations. It leaves open what a different choice of representation could accomplish in general.

## Checks

[Integer and rational verifier](influence.py) · [output](influence.log). The small cube checks enumerate every vertex and edge in four cases, including all 8,192 vertices at $r=3,L=3$. These checks use the same construction with small independent choices of $r,L$. Independent binomial sums verify the per-coordinate inequalities for the paper's full exponent range at selected odd $L$ through 255. Displayed intervals round outward. The arguments for arbitrary laws and dimensions are written proofs.
