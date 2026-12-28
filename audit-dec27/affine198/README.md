# Note 198. Which output and error bounds hold together?

**The main theorem and the long-output corollary both match their printed guarantees.** They use different parameters. Passing the short construction's certified dimension directly to the long-output proof would leave too little room at infinitely many valid lengths. The actual Lean proof avoids that step.

For the parameters used in the long-output proof we also get a concrete cutoff. Among cutoffs of the form $n\ge 2^{2^j}$ for natural $j$, the least $j$ sufficient for all the proof's [`Suitable` conditions][suitable] uniformly over admissible $k$ is **94**. This is a threshold for those conditions. It gives no lower bound on the input length at which the extractor itself can work.

## The claims and distributions

Write $h=\log_2 n$. The [printed conventions][conventions] and the [Lean definitions][defs] use one deterministic polynomial-time algorithm given the parameters and the input. The target dimension $k$ is a parameter. The actual subspace and its offset are absent from the algorithm's input. For each pair $(n,k)$ the same map has to work on **every** translate of every subspace of dimension at least $k$.

| Result for $h^{100}\le k\le n$ | Output bits | Maximum statistical distance | Length condition |
|---|---:|---:|---|
| [Theorem 1.2][paper], [named Lean construction][main] | At least $k^{1/40}/2$ | $2^{-k^{1/60}}$ | $n\ge 2^{1000}$ in Lean |
| [Corollary 9.9][paperlong], [Lean proof][long] | $\lfloor 9k/10\rfloor$ | $2^{-k^{1/90}}$ in Lean | All sufficiently large $n$ |

In the [formal statements][statements] the family and its polynomial-time proof precede the length and dimension quantifiers. For the negligible-error statement the family is also fixed before the inverse-polynomial exponent. Indeed $k^{1/90}\ge h^{10/9}$, eventually larger than $Ch$ for any fixed $C$. This is uniform in $k$. The short output's stronger error bound is never promised at the long output length.

A uniform vector in $U$ translated by $x_0$ samples the affine space bijectively. [`Close`][close] compares probabilities on **every event**, so it tests the whole output distribution. The [source's counting equivalence][count] gives exactly the fraction of points producing outputs in each event, compared with its size divided by $2^m$. Its [time bound][time] gives one machine and one polynomial in $n$ for $k\le n$. The [admissible range][range] is nonempty even at the explicit cutoff.

## Why the bin choice changes

Set $c=\lceil h\rceil$, $\chi=6c$ and $m=8L\chi$. [Theorem 9.1][bins] supplies error $2^{-L/2}$ when $L$ is a power of two at least $8\chi$ and the dimension is at least $m^{28}$. The [formal construction][election] also fills short lists of candidates before evaluation, where the [printed construction][padding] pads the evaluated image. The [authors describe these changes][changes]. The theorem requires an explicit family meeting the bounds, without asserting identical outputs from those implementations.

The paper chooses the largest power of two with $10m^{28}\le k$. The [formal short construction][shortbins] uses

$$
L=2^{\lfloor (\log_2 k)/28\rfloor-\lceil\log_2(48c)\rceil}.
$$

Its proof ensures $m^{28}\le k$, sufficient for Theorem 1.2. For [lengthening][lengthen], fixing an output of the seeded linear map can reduce the available dimension to $k-\lfloor9k/10\rfloor$. The first extractor has to work at that residual dimension.

To see the difference, let $v\ge6$, $a=84\cdot 2^v$ and $n=k=2^a$. These inputs are admissible since $a\le 2^{v+7}$ and $100(v+7)\le84\cdot 2^v$ for $v\ge6$. Now $c=a$, $28\mid a$, and $48a=4032\cdot2^v$ has ceiling binary logarithm $12+v$. Consequently

$$
m=\frac{63}{64}2^{a/28},\qquad
m^{28}=\left(\frac{63}{64}\right)^{28} k> k/2 \ge k-\lfloor9k/10\rfloor.
$$

This rules out reusing the **dimension guarantee** alone. It says nothing about actual failure at smaller dimensions. [`long_output`][long] instead applies Theorem 9.1 with its own $L$, truncates to a seed, and invokes the lengthening lemma. The two uses of the same input need no independence assumption. For each fixed seed value, the fibers of the corresponding linear map are affine, so the short extractor estimate applies on each nonempty fiber. Summing over the possible seeds costs a factor of $2^d$ for $d$ seed bits.

## A cutoff for the actual long-output proof

Let $a=\lfloor\log_2 k\rfloor$. The [rounded roots][roots] used in the proof give

$$
L=2^{\lfloor a/40\rfloor+1},\qquad
\nu=2^{\lfloor a/90\rfloor+1}+1,\qquad d=23000\nu^2.
$$

**Sufficiency.** If $h\ge2^{94}$, then $c\ge 2^{94}$, $k\ge2^{9400}$ and $(c-1)^{100}\le k$. Put $l=L/2$ and $t=c-1$. We have $l^{40}\le k$, so $(lt)^{2800}\le k^{70+28}$. Since $2^{18800}\le k^2$, taking hundredth roots gives $2^{188}(lt)^{28}\le k$. Also $256c\le257t$, whence

$$
10m^{28}=10(96lc)^{28}
\le 10(96\cdot257/256)^{28}(lt)^{28}
\le 2^{188}(lt)^{28}\le k.
$$

The other integer estimates give $48c\le L$, $0<\nu$, $c\le\nu$, $200\nu\le k$, $d\le m$, $2(d+\nu)\le L$ and $k<(\nu-1)^{90}$. Thus $n\le2^c\le2^\nu$, and the total error in the long-output argument satisfies

$$
2^d\,2^{-L/2}+2^{-\nu}\le 2^{1-\nu}\le2^{-k^{1/90}}.
$$

**Why $j=93$ does not suffice.** Take $c=3\cdot2^{92}$, $n=2^c$ and $k=2^{9360}$. Then $2^{93}\le c$ and $c^{100}\le k\le n$. Here $L=2^{235}$ and $m=144\cdot 2^{327}$. Since $10\cdot144^{28}>2^{204}$ we have $10m^{28}>k$. This witness is above every smaller proposed cutoff of the given form. The statement of Corollary 9.9 has no such proposed cutoff.

## Reproduction and limits

Run `sh audit-dec27/affine198/replay.sh /path/to/pinned/crypto-notes` from the audit root. The script compiles [Reuse.lean](Reuse.lean) and [Threshold.lean](Threshold.lean) against Std with Lean 4.34.1, warnings as errors and a numeric exponent evaluation limit of 20,000 for the large constants. It checks [fourteen dependency reports](expected.log). [check.py](check.py) matches twelve source fragments at the named paths and runs [exact integer checks](expected-python.log).

The Lean files independently express the integer formulas using `Nat.log2` for floor binary logarithm. They prove the bin ratio and residual inequality, the universal sufficient integer inequalities and the lower witness. The identification with the pinned definitions, passage from real logarithms to the integer hypotheses, real error comparison, and application to the probability and time statements are written arguments. The replay does not rebuild the upstream development or evaluate an extractor table.

[conventions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/tex/frobenius.tex#L5
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/tex/intro.tex#L28-L34
[paperlong]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/tex/polylog.tex#L179-L187
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Definitions.lean#L25-L51
[close]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Definitions.lean#L131-L166
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Main.lean#L14-L31
[long]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/LongOutput.lean#L17-L37
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Statements.lean#L15-L42
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Sanity.lean#L115-L136
[time]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Sanity.lean#L200-L223
[range]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Sanity.lean#L17-L35
[bins]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/tex/polylog.tex#L5-L13
[election]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Election/Construction.lean#L48-L84
[padding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/tex/polylog.tex#L39-L43
[changes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/README.md#L35-L42
[shortbins]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Parameters.lean#L28-L48
[lengthen]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Lengthening.lean#L26-L56
[roots]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Parameters.lean#L83-L98
[suitable]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Parameters.lean#L105-L117
