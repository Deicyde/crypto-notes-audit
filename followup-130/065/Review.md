# Note 65 · Decryption at the last admissible rank

**The strict inequality in the paper carries through to the zero-error theorem, including odd matrix sizes.** The [construction][paper] assumes $(4t+2)r<n$, with $n$ standing for the paper’s $\lambda$. [NeverErrs][claim] retains that condition and $t\le J$. The [last step][proof] specializes a bound valid for any distribution supported on choices of weight at most $t$.

After cancellation, there are two sums of at most $t$ matrices of rank at most $r$, plus a corner matrix. The [rank bound and decoder][rank] give total rank at most $u=(2t+1)r$ for zero. For one the rank is at least $n-u$, because the identity is the sum of the received matrix and the residual noise. The [support argument][support] applies this to both draws of the secret.

Take $t=r=J=1$ and $n=7$. Choose both weight-one secrets and, for the three noise matrices, the diagonal projections onto three distinct coordinates. Each projection is the product of a column and the matching row, so the choices occur in the stated support. The ranks are 3 and 4. Both bounds are attained and the strict test $2\,\mathrm{rank}<7$ distinguishes them. Flooring $n/2$ before the strict test would change that comparison. Lean doubles the rank instead.

The standalone result checks the final integer decision for arbitrary admissible bounds and both ranks at seven. The rank estimates above come from the source.

Run `lean +leanprover/lean4:v4.34.1 Check.lean` here for the [standalone check](Check.lean) and compare the [axiom reports](Check.log). This review covers honest correctness only. We read the source without rebuilding the upstream project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000065-pke-from-planted-xor/tex/scheme.tex#L12-L23
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000065-pke-from-planted-xor/lean/PlantedXor/Statements.lean#L79-L81
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000065-pke-from-planted-xor/lean/PlantedXor/Scheme.lean#L47-L49
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000065-pke-from-planted-xor/lean/PlantedXor/Scheme/Correctness.lean#L33-L62
[support]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000065-pke-from-planted-xor/lean/PlantedXor/Scheme/Correctness.lean#L64-L75
