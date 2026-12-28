# Note 217 · Which plane pays for a sliced edge?

**Finding 75 leaves the main theorem intact.** We replayed [Theorem 1.1][intro] in Lean, removed the proofs of the two probability estimates, and proved stronger bounds with the same hypotheses. One tempting shortcut fails even if every edge has exactly one cut. In the example below, the plane that cuts the edge and the plane used to control the sampling probabilities have to be different.

| Quantity | [Original Lean proof](Original.log) | [Second Lean proof](Revised.log) |
| --- | ---: | ---: |
| Multiplier on expected influence in one direction | 12 | 5/2 |
| Multiplier on expected exponent sum after summing directions, before conditioning | 48 | 10 |
| Coefficient in the incident-edge bound and denominator in the full-cover bound | 49 | 11 |
| Denominator coefficient in the per-bit, gate and wire lower bounds for parity | 98 | 22 |

For example, if $m$ hyperplanes slice every cube edge in dimension $n\ge3$, the second Lean proof gives $m\ge n/(11\lceil\log_2 n\rceil)$. For $n\ge4$ the resulting wire lower bound is $n(n-1)/(22\lceil\log_2 n\rceil)$.

The two geometric conclusions also hold in the [affine subspace formulation][geometry]. A [separate written argument](Edge.md) gets the geometric coefficient down to **9** using a signed determinant. Its polynomial certificate was checked with exact integers. The Lean result here uses **11**. Both improvements are relative to the constants in the pinned note. Neither argument removes the logarithm or claims an optimal constant.

## A full cover on which the choices separate

On the three-cube use the zero sets of

$$
a=13(1-2x)+12(z-y),\qquad b=1+4x-6y,\qquad c=5-4x-6z.
$$

Their signs depend only on $x,y,z$ respectively. All three are necessary, every edge is cut exactly once and the forms miss all vertices. Consider direction $x$. For the [paper's experiment][experiment] write $P=a^{k_1}b^{k_2}c^{k_3}$ and $Q_h=P/h$ when all exponents are positive. The squared score of plane $h$ is

$$
M_h=w_{h,x}^2\|Q_h\|^2/\|P\|^2,
$$

where the squared norm sums over cube vertices. The [exceptional test][small] asks if any score reaches eight.

Take all three exponents equal to an even $j\ge4$. The absolute value of $abc$ is 65 when $y=z$ and 25 otherwise, at both ends of each edge. Thus $P$ is **constant along every edge in this direction**. It has zero directional influence even though the chance of seeing a sliced edge is one.

Writing $r=(5/13)^{2j}$, summing the eight squares gives

$$
M_a=\frac{4+338(1+1/625)r}{1+r}<8,
\qquad M_b=M_c=208/25>8.
$$

For the first score, the two endpoint magnitudes of $a$ are 13 and 13 when $y=z$, and 1 and 25 otherwise. For the other scores the two magnitudes are always 1 and 5. The first inequality already holds at four and the expression decreases with $j$. The only cutter is $a$. Every plane that passes the exceptional test misses every edge in this direction. Neither $Q_b$ nor $Q_c$ changes sign along those edges, but both have directional influence $16/13$.

The cap for three planes is eight. **The single draw $(8,8,8)$ has probability $1/8$.** [Enumerating](blocks.py) all 512 positive draws gives [total probability $4161/32768$](blocks.log) for zero directional influence with the cutter below eight and at least one noncutter above it. These are probabilities before conditioning.

The effect persists in higher dimensions. Take disjoint copies on $3s$ bits. For each triple the other factors cancel in the norm ratios. The largest even exponent below or equal to the cap has probability at least $1/4$ in each coordinate. Conditional on positivity, the triples remain independent and each has probability at least $1/64$ of drawing this exponent three times. At least one direction therefore exhibits the separation with conditional probability at least $1-(63/64)^s$.

The [first probability estimate][hidden] chooses a cutter only outside the exceptional event. The [second][small] uses the largest quotient to bound influence and never requires that plane to slice. The example is compatible with both.

## A proof that treats every positive draw the same way

Fix a direction and a positive exponent vector $k$. Let $S$ denote the probability of seeing a cut in that direction when sampling proportional to $P^2$. Write $I$ for the [normalized influence][influence] of $P$. For a vertex $x$ with opposite endpoint $x'$ put

$$
D_x(Q)=\frac{(Q(x)-Q(x'))^2}{\|Q\|^2}.
$$

Choose a cutter $f(x)$ whenever there is a cut, using only the vertex. At other vertices use any plane. Independently choose $g(k)$ with maximum squared score $M$, breaking ties by least index. Write $A=\sum_x D_x(Q_{f(x)})$ and $B=\sum_x D_x(Q_{g(k)})$. With no planes the directional claim is immediate.

1. **Each edge.** For a cutting form with endpoint values $a,b$ and corresponding quotient values $u,v$, the inequality
   $$(au)^2+(bv)^2\le(au-bv)^2+(a-b)^2(u-v)^2/8$$
   follows by expanding squares and using $ab<0$. Sum at both ends of every sliced edge, then use nonnegativity on the remaining edges. This gives $2S\le I+MA/8$. The two ends may even choose different cutters.
2. **The largest quotient.** [Completing squares](Energy.lean) for its two endpoint values gives $3M\le2MB+16$ without a lower cutoff on $M$.
3. **Combine.** Put $t=S-I/2$. If $t>0$, then $M>0$, $t\le1$ and $16t\le MA$. Multiply the second bound by $t$ to obtain $3Mt\le2MB+MA$. Thus $3S\le3I/2+2B+A$ in all cases. See [Combined.lean](Combined.lean).

Let $X$ denote the expected influence over the full law. When summing with the original probabilities over positive draws, the totals for $A$ and $B$ are each at most $2X$. For $A$, lowering the exponent at a fixed vertex is injective because its cutter is fixed. For $B$, injectivity is exactly the [authors' no-collision argument][choice]. Both shifts cost at most two by [admissibility][law]. [Averaging](Average.lean) gives the factor $(3/2+4+2)/3=5/2$.

The [Fourier estimate][influence] and [conditioning argument][finish] now give a vertex with at most $640/63$ times the expected exponent sum in incident cuts. Rounding up to eleven and using the paper's coin distribution proves part (a). For (b), the case $64m>n$ needs a new [small-dimension check](Last.lean). The ceiling of the logarithm is at least two, three and six on the ranges $3$–$22$, $23$–$32$ and $33$ onward. These bounds suffice since $m\ge1$ here. The [parity argument][parity] doubles the denominator coefficient when it restricts a bit both ways.

## Finding 75 and the limits of this test

[Finding 75](../../proof-scope/Influence.md) concerns what the degree measures. The proof only needs an upper bound on the degree of the function on the cube. The sum of the exponents supplies one even for the constant forms allowed by Lean. [The exact minimum of that sum in expectation](Law.md) confirms that dependence can reduce the cost but leaves the logarithm in Section 5. [Actual multilinear degree](Degree.md) behaves differently even for essential full covers. That calculation concerns a restricted class of covers and gives no linear lower bound for all families.

## Replay

Use Python 3.10 or later, Lean 4.34.1 and an absolute LEAN_PATH for the [pinned Mathlib and its dependencies][lake]. From this directory, with a checkout containing the pinned source commit, run

```sh
sh replay.sh /path/to/crypto-notes
python3 -I -B blocks.py | diff -u blocks.log -
```

The [collector](collect.py) groups 36 pinned Lean source bodies for the original run. The alternate build uses the same 27-file base, omits the hidden-edge file and keeps only the selection argument from the small-spread file. It adds the new proof, copies seven propositions with the improved constants and adjusts the downstream proofs. [Trace.lean](Trace.lean) rejects the alternate build if any of seven removed declarations remains available. Both logs print the propositions, selected proof dependencies and 44 axiom reports each. Only the standard three axioms occur. The independent Section 5 theorem still uses the original pairing lemma. The [replay](replay.sh) compares both Lean logs and the Python transcripts for the three linked analyses. This covers the specified results within the project.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/intro.tex#L13-L19
[geometry]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Geometry.lean#L87-L107
[experiment]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L14-L32
[small]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L48-L71
[hidden]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L34-L46
[influence]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing/Influence.lean#L19-L54
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing/SmallSpread.lean#L47-L90
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Definitions.lean#L69-L83
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing.lean#L31-L77
[parity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Parity.lean#L35-L78
[lake]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lakefile.toml#L5-L13
