# Note 198 · Can the proof reuse the same extractor?

**The dimension guarantee for Lean’s main construction can fall short of what the paper needs in its next proof, by a factor approaching ten.** The paper reserves enough dimension. Lean chooses a different extractor for the second proof. Both results survive. The [authors describe the different choices][disclosure]. Here we check why the choice matters.

## The two requirements

[Theorem 1.2][paper] asks for at least $k^{1/40}/2$ bits with error at most $2^{-k^{1/60}}$. The [formal statement][statement] chooses one polynomial-time family before quantifying over $n$ and $k$. Its [definition][def] tests every affine source of dimension at least $k$.

For a bin of size $L$, put $\chi=6\lceil\log_2 n\rceil$ and $m=8L\chi$. [Theorem 9.1][bins] guarantees extraction down to dimension $m^{28}$. The [main proof in Lean][main] uses $m^{28}\le k$, plus the length and error inequalities from [binSize_fits][parameters]. This suffices for Theorem 1.2.

In [Corollary 9.9][paperlong] the paper fixes up to $\lfloor 9k/10\rfloor$ independent linear equations. The remaining dimension can be as low as $\lceil k/10\rceil$. That is why the [printed choice of bin][bins] already imposes $10m^{28}\le k$. The [formal lengthening lemma][length] also needs a guarantee at the reduced dimension.

## An exact instance

Take $n=k=2^{1344}$. Then $8\chi=64512$ and $\lceil\log_2(8\chi)\rceil=16$. The [formal bin size][parameters] is $2^{1344/28-16}=2^{32}$. This gives

$$
\frac{m^{28}}{k}=\left(\frac{64512}{65536}\right)^{28}
=\left(\frac{63}{64}\right)^{28}>0.64.
$$

The paper takes $L=2^{31}$. Halving the bin divides the required dimension by $2^{28}$, enough to meet the stricter condition. Both choices still meet the length and error targets. The formal main construction’s guarantee alone says nothing about sources at the reduced dimension. This comparison does not show that the extractor itself fails there.

## Arbitrarily large examples

For each integer $d\ge16$, take $q=28\lfloor 2^d/1344\rfloor$ and $n=k=2^q$. These are admissible since $q^{100}\le2^q$ at 1344 and $2^q/q^{100}$ increases thereafter. Write $r=48q/2^d$. Then $1-1344/2^d<r\le1$, so $\lceil\log_2(8\chi)\rceil=d$. The formal bin is $2^{q/28-d}$ and $m^{28}/k=r^{28}\to1$. Consequently $m^{28}/\lceil k/10\rceil\to10$. Even the integer rounding of the remaining dimension cannot resolve this difference.

## What the formal proof uses

[long_output][long] starts again from Theorem 9.1, with $L=2^{\lfloor\log_2(k)/40\rfloor+1}$. The [suitability condition][fit] explicitly restores $10m^{28}\le k$ for [sufficiently large lengths][eventual]. At $k=2^{1344}$ this new choice is $2^{34}$ and still fails that condition. The [corollary][statement] has its own unspecified threshold, so the $2^{1000}$ cutoff for Theorem 1.2 cannot be carried over by this argument.

## Reproduction

Run `lean +leanprover/lean4:v4.34.1 Bounds.lean` here. The [standalone arithmetic proof](Bounds.lean) checks the concrete instance by exact integer inequalities, including the ceiling on the remaining dimension. All [three results](Bounds.log) use no axioms. The limiting argument is written above. We inspected the upstream sources without rebuilding the project.

[disclosure]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/README.md#L42
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/tex/intro.tex#L28-L34
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Statements.lean#L15-L32
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Definitions.lean#L32-L51
[bins]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/tex/polylog.tex#L5-L13
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Main.lean#L14-L31
[parameters]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Parameters.lean#L28-L39
[paperlong]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/tex/polylog.tex#L179-L185
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Lengthening.lean#L26-L43
[long]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/LongOutput.lean#L17-L37
[fit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Parameters.lean#L105-L117
[eventual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000198-affine-extractors-negligible-error/lean/AffineExtractors/Parameters.lean#L131-L157
