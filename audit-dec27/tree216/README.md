# Note 216 · The exact radius for label agreement

**The cutoff is 254.** Run the full and truncated series with the same Gaussian inputs, as in the [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L153). Let $D_r$ be the event that at least one label in the radius-$r$ ball differs between the two runs. Then

$$
\Pr(D_{254})<2^{-160}<\Pr(D_{255}).
$$

This settles what happens at the two larger radii left open by the [earlier estimate](../../v1-audit/216/README.md#recovering-the-papers-error-bound) in finding 15. The stronger bound holds at 250 and fails at 300. In particular, simply lowering the error in Lean's [radius-300 statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Truncation.lean#L81-L100) to the paper's number would make that statement false.

[Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/intro.tex#L12-L14) survives. After [241 rounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Local.lean#L134-L144), the [edge calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule.lean#L44-L57) needs radius 242 and the [appendix calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Clusters/Probability.lean#L38-L51) needs 247. The [formal theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L9-L19) and its [transfer argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L104-L131) use the original, valid allowance. A label disagreement need not change the final color.

## One vertex

Set $a=2^{-416}$ and $s=(4087/4096)^{131072}$. Direct integer comparisons after squaring give $1.03a<s<1.04a$. Write $X$ for the truncated value before [thresholding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Definition.lean#L16-L43), including the Gaussian at the vertex. Write $U$ for the discarded part, so the full value is $X+U$. At this vertex the variables are independent centered Gaussians of variances

$$
v=3(1-s^2)+1/64,\qquad w=3s^2.
$$

Indeed the [series](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Field.lean#L19-L46) uses disjoint arc variables at different depths and in the three [incoming branches](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Variables.lean#L48-L90). Each branch has [partial variance](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Field.lean#L92-L105) $1-s^2$ and [tail variance](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Field.lean#L127-L145) $s^2$. The independent vertex variable appears only in $X$.

In particular $3<v<3.02$, $w<4a^2$ and $4.2<\sqrt{2\pi v}<4.4$. Integrating the normal density gives $\mathbb E|U|=s\sqrt{6/\pi}<1.5a$. Since $1.38<\sqrt{6/\pi}<1.42$ and $|U|\mathbf 1_{|U|>0.001}\le1000 U^2$, we also have

$$
\mathbb E[|U|\mathbf 1_{|U|\le0.001}]>(1.03)(1.38)a-4000a^2>1.4a.
$$

Condition on $U$. At each of the three thresholds, crossing requires $X$ to lie in an interval of length $|U|$. Its density is at most $1/4.2$. For $|U|\le0.001$, the intervals are disjoint. On the middle interval $|X|\le0.033$, giving density above $0.22$. On each outer interval $|X|<1.8$, giving density above $0.13$. For these estimates use $3<\pi<22/7$, $e^{-0.001}\ge0.999$ and $e^{-0.54}\ge1-0.54+0.54^2/2-0.54^3/6$. Hence the single-site probability $p$ satisfies

$$
0.672a=(0.22+2\cdot0.13)1.4a<p<3\cdot1.5a/4.2.
$$

## Why overlaps cannot absorb the excess

For two different vertices $i,j$, condition instead on **all arc variables**. The only randomness left at each vertex is its own independent vertex Gaussian. The [threshold bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Truncation.lean#L14-L33) gives conditional change probability at most $12|U_i|$ at the first vertex, and likewise at the second. Thus the joint probability is at most $144\mathbb E|U_iU_j|\le144w<576a^2$ by Cauchy–Schwarz. This step allows arbitrary correlations among the discarded parts.

There are [exactly](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Background/Balls.lean#L90-L98) $M_r=3\cdot2^r-2$ vertices in the ball. The union bound gives $\Pr(D_{254})<M_{254}\cdot 3\cdot1.5a/4.2<2^{-160}$. Subtracting all pair intersections gives

$$
\Pr(D_{255})> M_{255}\cdot0.672a-M_{255}^2\cdot576a^2>2^{-160}.
$$

The events increase with radius, proving the cutoff for every nonnegative integer radius.

## Reproduction and scope

Run `sh replay.sh` here with Lean 4.34.1. [Sharp.lean](Sharp.lean) checks the integer comparisons for the scale, moment and density estimates and both final probability bounds. The [runner](replay.sh) compares [ten axiom-free reports](expected.log). The Gaussian laws, independence argument, analytic estimates and reduction to those integer comparisons are written proofs. This check uses Init only and does not rebuild the upstream probability development.
