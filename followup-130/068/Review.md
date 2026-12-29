# Note 68 · The equality case in the rank test

**The cutoff includes rank exactly $r^2$, and the printed probability bound covers the entire equality case.** The [construction][paper] specifies an even $n$ and $8r^2\le n^2/2$. Its [error guarantee][claim] appears in [SchemeIsCorrect][formal] for all natural $n,r$. The [general proof][proof] allows any number of codewords $K$ and any table side $v$. The specialization $v=8r^2$ produces the stated exponent independently of $K$.

For a zero bit, the codeword cancels. [The factorization][rank] through $r^2$ coordinates forces the received rank to be at most $r^2$. The [decoder][dec] includes equality. For a one bit the received table is uniform even after fixing the added matrix, since translation permutes all binary tables.

At $n=4,r=1$ the printed dimension bound holds with equality. Exactly one $8\times8$ binary matrix has rank zero. Rank one contributes $(2^8-1)^2$ more because every nonzero column times a nonzero row gives a unique rank-one matrix over the two-element field. The error for a one bit is therefore $65026/2^{64}$, below the claimed $2^{-47}=131072/2^{64}$. Almost all the error in this example lies at the cutoff itself.

For $r=1,2,3$ the script counts matrices by appending rows. At rank $j$, exactly $2^j$ of the $2^v$ rows keep the rank unchanged. This checks the full rank distribution without drawing samples.

Run `python3 -B check.py` here for the [independent check](check.py) and compare the [output](check.log). This review covers honest correctness only. We read the source without rebuilding the upstream project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000068-pke-from-plain-minrank/tex/scheme.tex#L20-L33
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000068-pke-from-plain-minrank/tex/scheme.tex#L39-L40
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000068-pke-from-plain-minrank/lean/PlainMinRank/Statements.lean#L29-L31
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000068-pke-from-plain-minrank/lean/PlainMinRank/Scheme/Correctness.lean#L38-L56
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000068-pke-from-plain-minrank/lean/PlainMinRank/Scheme/Correctness.lean#L14-L36
[dec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000068-pke-from-plain-minrank/lean/PlainMinRank/Definitions.lean#L118-L135
