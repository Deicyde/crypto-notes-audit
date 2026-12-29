# Note 76 · Even numbers of batches in the agreement proof

**The paper requires odd repetition counts. The formal choice can be even, and the proof includes the tie.** The [paper][paper] takes a majority of $\lambda$ votes. The [formal count][count] squares the [binary length][length] of the scale. For example, a [scale][scale] of $2^{35}$ gives $\lambda=1296$. The [formal majority][majority] returns zero on a tie.

In each batch the vote equals Bob’s bit whenever the two strings agree. If a strict majority of batches agree, the majority of votes must give that bit. Hence failure requires at least $\lceil\lambda/2\rceil$ disagreeing batches. This includes exactly 648 out of 1296. No assumption about the votes on those batches is necessary.

The [formal argument][proof] uses independence of batches and an error bound of $1/4$ per batch. The [application][use] obtains that bound from $300/\lambda$ for $\lambda\ge1200$. Hoeffding’s inequality gives $e^{-\lambda/8}$ even with ties counted as failures.

We can also recover the [printed numerical estimate][printed] for even counts under the paper’s own premises. Given its [bound][premise] of $p=301\lambda\beta$ per independent batch, a union bound over sets of $\lceil\lambda/2\rceil$ failures gives at most $2^\lambda p^{\lambda/2}=(1204\lambda\beta)^{\lambda/2}$ when $p\le1$. For $p>1$ the right side exceeds one. This calculation is separate from the asymptotic argument in Lean.

Run `lean +leanprover/lean4:v4.34.1 Check.lean` here for the [standalone check](Check.lean) and compare the [axiom reports](Check.log). This review covers honest correctness only. We read the source without rebuilding the upstream project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000076-merkle-puzzles-from-3sum-apsp/tex/merkle.tex#L16-L23
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000076-merkle-puzzles-from-3sum-apsp/lean/MerklePuzzles/Cost/Growth.lean#L169-L172
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000076-merkle-puzzles-from-3sum-apsp/lean/MerklePuzzles/Cost/Growth.lean#L123
[scale]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000076-merkle-puzzles-from-3sum-apsp/lean/MerklePuzzles/Cost/Growth.lean#L14-L22
[majority]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000076-merkle-puzzles-from-3sum-apsp/lean/MerklePuzzles/Definitions/Construction/Merkle.lean#L63-L65
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000076-merkle-puzzles-from-3sum-apsp/lean/MerklePuzzles/Merkle/Parities.lean#L30-L57
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000076-merkle-puzzles-from-3sum-apsp/lean/MerklePuzzles/Merkle.lean#L39-L53
[printed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000076-merkle-puzzles-from-3sum-apsp/tex/merkle.tex#L33-L35
[premise]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000076-merkle-puzzles-from-3sum-apsp/tex/merkle.tex#L40-L43
