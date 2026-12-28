# Note 148 · Does the change of shift alter the proof of Theorem 8.2?

**The two calculations give opposite signs at the first step on a genuine input. Their final signed sums agree exactly.** In particular, transferring a bound by comparing the absolute values at each step would fail. The [formal proof][final] bounds its own sum and needs no such comparison.

## An example with a nonzero pair coefficient

Take a one-by-one matrix over the two-element field, with entry

$$
f(x,y,u,v)=x(1+u+v+uv+y(u+v)).
$$

This is a degree-three [pointwise projection][thm]. Fixing the first two bits to 00, 01, 10 and 11 gives zero, zero, NOR and NAND on the last two bits. All four inputs matter. The [signed average][pair] for the pair $x,y$ on its rank function is $(0-0-1/4+3/4)/4=1/8$.

For each weight $c=1,2$, the [paper][blocks] groups monomials by the number of their weight-$c$ variables plus a uniform shift from 0 through 7. A cut keeps only entries inside a common block. At degree three the block widths are 1, 2, 4 and 8, followed by no cut. [Lean][cut] uses the same widths here but starts with zero shift on the full matrix, then selects a submatrix by fixing monomial exponents. Each contracted variable of weight $c$ contributes one to the count even after it disappears from the smaller cube.

The order matters. At $x=y=1$ and base $u=v=0$, both remaining variables of weight $c$, multiplication by $1+uv$ sends $v$ to $v+uv$. A width-two cut removes the entry from $v$ to $uv$ because the counts are 1 and 2. Contracting $v$ first gives $1+u$ on the smaller cube. A fresh zero shift would retain the entry from 1 to $u$. The [prescribed shift increment][restriction] correctly removes it.

## Does averaging remove the discrepancy?

Write $Q_k$ for the cut at step $k$, $Q_4$ for the uncut map and $\beta_M(r,s)$ for the [rank][corner] of the corner with column weight at most $r$ and row weight at least $s$, minus the rank with threshold $s+1$. For each step we computed the [correction][step] in the centered monomial basis, with one factor $z_i-b_i$ per selected bit

$$
\sum_{r\ge0}q^r\sum_{m=1}^{12}
\big(\beta_{Q_k}(r,r+m)-\beta_{Q_{k+1}Q_k}(r,r+m)\big).
$$

We subtracted the $c=2$ result from the $c=1$ result, including the signed average over $x,y$ and the other restriction weights. We compared the [paper's sum][sum] with [Lean's sum][leanSum] divided by four, the number of sets containing the pair. This puts them on the same scale.

* Write $A,B$ for [Lean's free factors][factors] at weights 1 and 2. Each remaining variable independently has either weight with probability one half. Given weight $g$ and free factor $a$, the three factors for free, deleted and contracted are $a$, $1/2-a$ and $1/(2q^g)-a$. A contracted variable adds $g$ to the monomial degree.
* In the [paper][gen], the free factors are $A/2,B/2$ and the fixed factor is $1-A(1+q)/2-B(1+q^2)/2$. We used a uniform shift independent of all base bits and weights.

The exact answers, as identities in these parameters for this input, are

$$
X=\frac{(1+q)B^2-A^2}{64},\qquad
T=\frac{q-1}{32}\big(A^2-(1+q)^2B^2\big).
$$

| Computation | Step 0 | Step 1 | Step 2 | Step 3 | Total |
|---|---:|---:|---:|---:|---:|
| Paper | $T/4$ | $3T/8$ | $3T/16$ | $3T/16$ | $T$ |
| Lean, normalized | $X$ | $T-X$ | $0$ | $0$ | $T$ |

For $A=B=1/4$ and $q>1$ near one, $X=q/1024>0$ while $T=-q(q-1)(q+2)/512<0$. The sum of absolute step contributions in Lean divided by its paper counterpart is $1+1/((q-1)(q+2))$. At $q=1.001$ the ratio exceeds 334. It has no finite upper bound even at this fixed degree.

These parameters are inside both estimation domains. Use $(12\log q,1+\log(5/8),1+\log(5/8))$ in the [paper][paperBox] and $(\log q,0,3/4-\log 2)$ in [Lean's central region][box] with its [exponential factors][exp]. The final integrations sample different sides of one. The comparison concerns the intermediate functions on their common domain.

## Why the proof still goes through

The [image calculation][step] identifies the inner sum at each $r$ with the change in the dimension of the image in degrees at most $r$. Indeed the product has the image of the coarser projection and the kernel of the finer one. These changes telescope **before** taking absolute values. Only the exact-count cut and uncut matrix survive. Both are independent of the shift. This argument also covers $q=1$, where cancelling a factor of $1-q$ alone would be inconclusive.

At either endpoint a contracted coordinate contributes an extra $q^g$ from its degree. Its flipped base bit is still uniform. Adding the deletion factor and the adjusted contraction factor gives $1-a(1+q^g)$. Averaging over $g$ gives exactly the fixed factor above. This explains the coinciding totals in general. Lean [proves the step][leanStep] on its own submatrices, [sums the steps][combine] and [compares the two scales][compare] before using the bound on its own correction. The example gives no failure of Theorem 8.2 or its scalar specialization.

## Reproduction

Run **python3 -B cuts.py** and compare [the transcript](cuts.log). The [script](cuts.py) builds one matrix from full-cube evaluations and the other by multiplying restricted monomials. It enumerates binary spans for ranks, checks the inherited shift, verifies that taking each product commutes with the chosen submatrix, checks the image identities, and compares all coefficients with the displayed formulas. It checks 4,608 and 9,216 transitions respectively. The general argument and correspondence with the sources were checked by hand. This is a finite calculation, with no upstream rebuild.

[final]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Projections.lean#L28-L59
[thm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/exact.tex#L9-L15
[pair]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/pairs.tex#L10-L14
[blocks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/idempotents.tex#L40-L46
[cut]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Projections/Cutting.lean#L36-L66
[restriction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/restrictions.tex#L10-L27
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/idempotents.tex#L82-L95
[sum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/idempotents.tex#L98-L114
[leanSum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Projections/Scales.lean#L68-L83
[factors]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Projections/Effects.lean#L22-L32
[gen]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/restrictions.tex#L67-L75
[paperBox]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/inequality.tex#L60-L68
[box]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Projections/Frullani.lean#L105-L130
[exp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Projections/Effects.lean#L71-L75
[leanStep]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Projections/Images.lean#L146-L154
[combine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Projections/Scales.lean#L159-L170
[compare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Projections/Scales.lean#L195-L213
[corner]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Projections/GradedPieces.lean#L27-L34
