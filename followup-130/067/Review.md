# Note 67 · Two ranks and an eventual size guarantee

**The two noise matrices may have different ranks. The proof has enough room even if both attain the largest admissible rank.** In the [paper][paper] one noise matrix is cropped before the operators are applied. The [formal cancellation][cancel] gives the bit times the identity plus one term with a single operator and a second term with both operators.

Write $u,v$ for the original ranks, in the order of the two terms, and $D$ for the side of the output matrix. Cropping cannot increase rank. The [rank proof][proof] gives residual rank at most $6u+36v$. It asks separately for $84u<D$ and $84v<D$. Multiplying these inequalities by 1 and 6 and dividing their sum by 7 gives $2(6u+36v)<D$. This argument does not require equal ranks or independence.

In fact the [output-size bound][size] and [noise hypothesis][noise] imply $144u<D$ and $144v<D$ [eventually][event]. Consequently the residual rank is strictly less than $7D/24$, leaving a gap of more than $5D/24$ to the decision threshold. The standalone check verifies both inequalities at the integer level.

The [construction theorem][claim] asserts [perfect correctness][def] for all supported keys and messages once the size is sufficiently large. The [final packaging][use] uses exactly that claim. For the version quantified over every size, the [index shift][shift] adds the starting index to $n$. Nothing in that step requires the unshifted implementation to work at small sizes.

Run `lean +leanprover/lean4:v4.34.1 Check.lean` here for the [standalone check](Check.lean) and compare the [axiom reports](Check.log). This review covers honest correctness only. We read the source without rebuilding the upstream project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000067-pke-from-oil-and-vinegar/tex/scheme.tex#L47-L54
[cancel]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000067-pke-from-oil-and-vinegar/lean/OilAndVinegar/Scheme/Correctness.lean#L16-L32
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000067-pke-from-oil-and-vinegar/lean/OilAndVinegar/Scheme/Correctness.lean#L34-L52
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000067-pke-from-oil-and-vinegar/lean/OilAndVinegar/Definitions/Construction.lean#L71
[noise]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000067-pke-from-oil-and-vinegar/lean/OilAndVinegar/Definitions/Construction.lean#L115
[event]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000067-pke-from-oil-and-vinegar/lean/OilAndVinegar/Scheme/Correctness.lean#L54-L67
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000067-pke-from-oil-and-vinegar/lean/OilAndVinegar/Definitions/Construction.lean#L147-L151
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000067-pke-from-oil-and-vinegar/lean/OilAndVinegar/Definitions/Encryption.lean#L20-L22
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000067-pke-from-oil-and-vinegar/lean/OilAndVinegar/Scheme.lean#L42
[shift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000067-pke-from-oil-and-vinegar/lean/OilAndVinegar/Scheme/Strings.lean#L57-L65
