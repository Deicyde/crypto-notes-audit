# Note 217 · What degree is forced on a full cover?

**Finding 75 does not invalidate Theorem 1.1.** For genuine hyperplanes the ordinary degree of $P_k=\prod_g\ell_g^{k_g}$ is exactly $K=\sum_g k_g$, since the highest homogeneous parts have nonzero product. On the cube, however, even an essential full cover can lose the entire logarithmic factor from [Section 5][log]. We determine the sharp cost for covers in which each edge is sliced an odd number of times and each form has a private cut.

Throughout, $n\ge3$. The $m$ forms miss all vertices and collectively slice every edge. Each form has a private edge sliced by no other form. Let $d(k)$ be the degree of the unique multilinear polynomial equal to $P_k$ on the cube. Write $p$ for the probability that all exponents are positive. [Admissibility][law] requires $p\ge p_0=63/64$ and $\nu(k)\le 2\nu(k-e_g)$ for positive vectors.

**When each edge is sliced an odd number of times, the infimum of $\mathbb E d(k)$ over these covers and all admissible laws is $21n/64$.** Every finite law costs strictly more. For the [paper's coins][coins] the conditional expectation given positivity is at least $n/3$, attained by the coordinate cover when the cap is even. These statements concern actual cube degree. [Lean][cost] uses the exponent sum, which is an upper bound in the [influence estimate][sum].

## An obstruction that works with dependent laws

For each subset of forms take the sign of its product. Let $D$ be the largest, over these signs, of the least degree of a polynomial strictly realizing the sign on the cube. For $m\ge4$ we prove

$$
3\mathbb E d(k)>pD.
$$

Here $D=n$ exactly when every edge is cut oddly. A sign alternating on every edge is parity up to a global sign, so the coefficient of the full character in any realizing polynomial is nonzero. For any other sign, choose positive magnitudes to cancel that coefficient, giving degree at most $n-1$. A product alternating on every edge must include every form because each has a private edge. This extends the [paper's parity argument][idea].

Fix a maximizing subset and denote its indicator by $s$. For three draws $k^1,k^2,k^3$ let $H$ count the coordinates where the parity of their sum differs from $s$. Multiply their three multilinear representatives and include one extra affine factor at each mismatch. The result realizes the chosen sign. Thus

$$
D\le d(k^1)+d(k^2)+d(k^3)+H .
$$

Let $Q$ be the law given positivity. Generate three draws, each with marginal $Q$, one coordinate at a time. In each row use its own past. If the conditional probabilities of an odd exponent and of exponent one are $q,b$, then

$$
1/3\le q\le(2+b)/3 .
$$

Indeed, lowering each even exponent yields an odd one. Lowering each odd exponent above one yields an even one. Both injections stay positive and preserve the past, with mass ratio at most two. These bounds also hold conditioning on any fixed values of other coordinates.

For the three current rows clip the probabilities $q_i$ at $2/3$, obtaining $r_i\in[1/3,2/3]$. We can make their three bits have precisely the desired parity. For odd parity put mass $a=(\sum_i r_i-1)/2$ on 111 and mass $r_i-a$ on the singleton at $i$. The interval bounds give nonnegative masses. For even parity apply this construction to $1-r_i$ and complement the bits. Flip zeros to ones as needed to restore the original marginals, at total mismatch probability at most $\sum_i(q_i-r_i)\le\sum_i b_i/3$. Draw each actual exponent conditionally on its bit and past. Summing over coordinates gives

$$
\mathbb E H\le B,\qquad B=\sum_g Q(k_g=1)>0.
$$

Strict positivity follows by lowering from any supported positive vector. Thus the positive part alone gives $3p\mathbb E_Q d\ge p(D-B)$. This step requires no private edges.

**The boundary pays for every mismatch.** Whenever $k_g=1$, the lowered vector has exactly one zero. These images are disjoint over $g$, and their masses are at least half the original masses. In particular $pB\le 2(1-p)$, giving $3\mathbb E_\nu d\ge pD-2(1-p)$ without private edges. If any other exponent is odd, that form's private edge forces the lowered product to change sign, hence have degree at least one. Given $k_g=1$, the chance that all other exponents are even is at most $(2/3)^{m-1}$ by successive conditioning. Consequently

$$
3\mathbb E_\nu d\ge pD+pB\left[\frac32\left(1-(2/3)^{m-1}\right)-1\right]>pD
$$

for $m\ge4$. For an odd cover $m\ge n$ by parity. The remaining case $m=n=3$ follows from the next calculation.

For independent paper coins conditional on positivity, all the odd probabilities are equal and at least $1/3$. When $s$ is all ones the formula for $a$ works even if this common probability exceeds $2/3$. Indeed, for three equal marginals $q$, each singleton gets mass $(1-q)/2$. Thus $H=0$ and $\mathbb E_Q d\ge n/3$.

## Exact optimum at the paper's cap for $m=n$ and odd coverage

Adding one factor for each even exponent recovers the parity sign, so $d(k)\ge\#\{g:k_g\text{ odd}\}$. Equality holds at every draw for $\ell_g=2x_g-1$, where $P_k$ is a single character and [vertex sampling][coins] is uniform. This cover has one strict cut on each edge. Every sampled vertex has exactly $n$ incident sliced edges.

Write $q_g=Q(k_g\text{ odd})$, $b_g=Q(k_g=1)$. At a forced one-zero boundary, each of the other $n-1$ coordinates is odd with probability at least $1/3$ under the generating conditional law. Therefore

$$
\mathbb E_\nu d\ge p\sum_g\left(q_g+\frac{n-1}{6}b_g\right)>pn/3.
$$

At cap $A=\lceil\log_2(64n)\rceil$, put $C=2\lfloor A/2\rfloor$ and $M=2^C-1$. The exact minimum over these covers and admissible laws supported up to $A$ is

$$
\boxed{\displaystyle p_0 n\left(\frac13+\frac{n-1}{6M}\right)}.
$$

Indeed $q_g\ge 1/3$, and the even masses at $2,4,\ldots,C$ sum to at most $2Mb_g/3$ by lowering to one. The maximum of $1/3$ and $1-2Mb_g/3$, plus $(n-1)b_g/6$, is minimized at $b_g=1/M$ since $M\ge32n-1$.

Give the positive region mass $p_0$ and take independent positive exponents with probabilities $2^{j-1}/M$ for $1\le j\le C$. They have odd probability $1/3$. Assign exactly half the source mass at every forced one-zero boundary and put the rest at the zero vector. This is admissible since $p_0 n/(2M)\le1/64$. On the coordinate cover this law attains the displayed minimum. Allowing larger even $C$ proves the asserted infimum. At $n=3$ the minimum with cap eight is $84/85$ versus $255/256$ for the paper's coins.

## Where the odd-coverage argument stops

On three bits use $1-2(x+y+z)$ and $5-2(x+y+z)$ together with either pair below.

| Other two forms | Cuts on the twelve edges | $D$ |
| --- | --- | --- |
| $1+2x+2y-2z$, $3-2x-2y-4z$ | Eleven single, one triple | 3 |
| $3-4x-2y-2z$, $3-2x-4y-2z$ | Eight single, four double | 2 |

Every plane has a private edge. In the second example the product of the two common forms is positive at 000 and 111 and negative at 001 and 110. Those two pairs have the same midpoint, so no affine form realizes this sign. This proves the lower bound of two. The double cuts exclude degree three for the sign obstruction. Both examples have actual conditional mean degree three under the paper's coins, illustrating why $D$ alone need not give the exact answer.

The source proof allows any multiplicities and [moves forms off the vertices][move]. The sharper bounds here require additional conditions and do not imply a linear slicing lower bound in general. The [earlier tied examples](../../audit-dec27/planes217/README.md) show why vertex avoidance matters.

[degree.py](degree.py) computes all 13,851 exponent vectors for the three covers by integer Fourier transforms, tests 9,826 couplings with exact fractions and checks the three-bit optimal law. It also compares all one-coordinate geometric prefix costs for $3\le n\le1024$. Run `python3 -I -B degree.py` and compare [degree.log](degree.log). The general proofs are written arguments.

[log]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/logarithm.tex#L9-L15
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Definitions.lean#L71-L84
[coins]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L14-L25
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Statements.lean#L65-L80
[sum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing.lean#L31-L54
[idea]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/idea.tex#L3-L10
[move]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing.lean#L58-L76
