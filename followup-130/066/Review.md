# Note 66 · What the rounding guarantee covers

**The exact and rounded implementations have distinct error guarantees.** The [paper][paper] gives $e^{-m}$ for the exact score rule. The [formal theorem][claim] and [its proof][proof] give the same guarantee and an additional $4^{-m}$ allowance for a rounded implementation.

The [conditions on rounding][round] bound the distance between the full key laws by $\eta=8^{-m}$ and impose the same bound on each full ciphertext law. The decoder must agree with the exact one whenever the absolute total score exceeds $\eta$. This is a condition on the decision. It does not force the two implementations to compute numerically close scores.

At total score zero the exact decoder returns one. [error_le][tie] charges every incorrect output to a signed score at most $\eta$, including the boundary where disagreement is allowed. The [probability calculation][tail] first conditions on the common prime and then uses the independent repetitions. The two distribution changes together add at most $2\eta$. Since $0\le\eta\le1$,

$$
e^{\eta-m}+2\eta\le e^{-m}(1+2\eta)+2\eta\le e^{-m}+4\eta.
$$

The [rounding proof][actual] uses $4\eta\le 4^{-m}$. Equality holds at $m=2$. At the [first permitted size][size], $m=1000$, the allowance exceeds this estimate by a factor of $2^{998}$. Thus rounding fits the stated budget even if the decoder makes an arbitrary choice on the boundary. The standalone check covers the last integer inequality after clearing denominators.

Run `lean +leanprover/lean4:v4.34.1 Check.lean` here for the [standalone check](Check.lean) and compare the [axiom reports](Check.log). This review covers honest correctness only. We read the source without rebuilding the upstream project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000066-pke-from-number-partitioning/tex/scheme.tex#L13-L22
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000066-pke-from-number-partitioning/lean/NumberPartitioning/Statements.lean#L41-L43
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000066-pke-from-number-partitioning/lean/NumberPartitioning/Main.lean#L30
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000066-pke-from-number-partitioning/lean/NumberPartitioning/Definitions/Scheme.lean#L132-L146
[tie]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000066-pke-from-number-partitioning/lean/NumberPartitioning/Scheme/Correctness.lean#L112-L125
[tail]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000066-pke-from-number-partitioning/lean/NumberPartitioning/Scheme/Correctness.lean#L79-L110
[actual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000066-pke-from-number-partitioning/lean/NumberPartitioning/Scheme/Correctness.lean#L127-L142
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000066-pke-from-number-partitioning/lean/NumberPartitioning/Definitions/Scheme.lean#L26-L32
