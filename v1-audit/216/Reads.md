# Note 216 · Does dependence at the edge of the ball threaten the bisection bound?

**Theorem 1.1 survives. The same rule proves the same cut bound starting at $2^{262418}$ vertices.** The [published sufficient size][paper] is $2^{525000}$. Our [Lean proof](Bound.lean) uses the actual [Proposition 7.1][good] with exactly its stated parameters, including the bias allowance. Both sizes are enormous. Neither is claimed to be necessary.

The most serious possibility was that converting a random coloring of the tree into a coloring of the graph could preserve every edge statistic but leave the two sides wildly unequal. This is possible in principle. The transfer proof gives an extra guarantee that rules it out.

* [All edge probabilities can be correct while the graph is monochromatic over 91% of the time.](Loops.md) The example matches the actual edge distributions on a connected cubic multigraph of the required order. The real transfer assigns this event vanishingly small probability.
* [The algorithm must coordinate the order of the random choices.](Fibers.md) Giving vertices separate orders in a four-vertex test raises the probability of cutting an edge from $3/8$ to $1/2$. Both sources use a common order. For the actual rule the transfer strictly improves the cut probability on every edge.
* [The conversion introduces positive correlation even at distance 524,770.](Locality.md) On the tree the two colors are already independent there. The [paper][variance] and [Lean][original] only discard correlations beyond that distance.

These three checks use written arguments and exact finite tests. The new Lean proof below does not assume any of the three strengthenings.

## What the proof can afford

Let $S$ be the number of red vertices, $N$ the order of the graph and $R=262385$ the radius. The [transfer lemma][transfer] supplies one independent uniform label at each vertex. A vertex can read only labels within distance $R$. Every label therefore influences at most $3\cdot 2^R$ colors by the [ball bound][ball], including when the graph has loops or repeated edges.

The published proof counts how many **pairs of colors** might share a label. We instead count how many **colors read any one label**. For indicators $X_w$ built from independent uniforms, if each label is read by at most $k$ outputs then

$$
\operatorname{Var}\left(\sum_w X_w\right)\le k\sum_w\operatorname{Var}(X_w).
$$

[The formal argument](Variance.lean) takes a real function of each Boolean color, enough for the red indicators. Each indicator has variance at most $1/4$. Thus

$$
\operatorname{Var}(S)\le\tfrac34\,2^R N,\qquad
\operatorname{bw}(G)\le(3\nu/2+\varepsilon)N+\sqrt{\tfrac34\,2^R N}+2,
$$

where $\nu$ is the tree cut probability and $\varepsilon$ the absolute bias. This uses the [same deterministic rebalancing lemma][move]. The proof bounds the mean of the sum of the cut and the imbalance, so both costs are paid by one coloring.

| Estimate using the stated bias and cut allowances | Error apart from $0.12019N$ | First exponent $e$ where this estimate suffices at $N=2^e$ |
| --- | --- | ---: |
| [Theorem 6.4][variance] | $2^R\sqrt N+2$ | 524804 |
| Count the readers of each label | $\sqrt{(3/4)2^R N}+2$ | 262418 |

At $N\ge2^{R+33}$ the square root in the second row is at most $0.0000095N$ and the final two edges cost at most $0.0000005N$. Adding both to $0.12019N$ gives $0.1202N$. The [integer check](reads.py) tests both neighboring powers for each row. Failure one power earlier concerns only the estimate. The [discussion of smaller graphs][discussion] describes why the original balance calculation used $4^R$.

## An independent proof of the variance inequality

Draw two independent labels per vertex. A mask $s$ chooses one label at each vertex. Its complement $\bar s$ chooses the others. For every fixed mask the two resulting colorings are independent copies. [Pair.lean](Pair.lean) proves this for the entire color vectors, without discretizing the labels. The table indexed by all masks takes only finitely many values.

Hold both sets of labels fixed. Write $h_w(s)=X_w(s)-X_w(\bar s)$, so $h_w(\bar s)=-h_w(s)$. [Signs.lean](Signs.lean) proves

$$
\sum_s\left(\sum_w h_w(s)\right)^2\le k\sum_w\sum_s h_w(s)^2.
$$

To see why, flip one bit of $s$. Split each function into the average and half the difference between its two values. In the sum of squares the cross terms cancel in pairs. Only the at most $k$ readers of this bit contribute to the difference, so Cauchy–Schwarz gives the desired bound for that part. The averages ignore the bit and remain odd under complementation. Repeat until each average is constant, hence zero by oddness. Now average the displayed inequality over the labels. For any fixed mask, the mean squared difference of the two independent copies is twice the variance. Cancel the common factor of twice the number of masks.

The factor $k$ is sharp under the read restriction alone. For example, all four vertices of the complete graph on four vertices can return the same nonconstant function of the four labels. All four colors are then identical. The [exact checks](reads.log) include every Boolean truth table for that example and 65,536 families in which each vertex can use its own bit and the next one along a fixed cycle.

## Proof dependencies and reproduction

[The replay](reads.sh) checks the three [main declarations][main] and three further results in [Trace.lean](Trace.lean). The latter prove the smaller sufficient order and recover both original statements with the new variance proof. All six use the same concrete [min-sum rule][rule] and [numerical bounds][numbers]. No witness or numerical statement is supplied as an axiom.

The [proof trace and axiom reports](Check.log) follow named constants in the Bisection namespace through the proof terms of five cut bounds. The two original deductions and the three replacements share 46 selected dependencies including both colors’ round and segment checks, the two endpoint estimates, the transfer and the rebalancing proof. Only the original paths visit `variance_reds_le`. Only the replacements visit `Reads.signs`. Both versions of the simple graph deduction use the same conversion to a multigraph. All 69 axiom reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. This trace tests selected dependencies. The axiom check is separate.

We compared all 95 dependency sources with the pin, including the 20 numerical modules from an earlier build. We [replayed those 20 compiled modules](Numerical.log) with Lean 4.34.1’s `leanchecker`, which uses Lean’s own kernel. The stored tables were reused. To repeat this part, point `LEAN_PATH` at an isolated directory containing just these 20 numerical modules, select the same toolchain and run `LEAN_NUM_THREADS=2 leanchecker -v Bisection`. We checked the other 75 bodies and the proof additions both in separate groups and together. The dependency and axiom logs matched.

Run `sh reads.sh /path/to/crypto-notes` in this directory with Lean 4.34.1 installed and `LEAN_PATH` set to the absolute Mathlib and dependency paths of the pinned project. This builds the numerical modules first. An optional second argument supplies a prior numerical build directory with matching sources and object files in its `Bisection` subtree. [The generator](transfer.py) reads the pinned Git objects. It groups 75 module bodies into sections, imports the other 20 modules and extracts the three declarations from the main file. The rest of the note, including the separate appendix on stars and pairs, is outside this replay.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L4-L10
[good]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L72-L78
[variance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L52-L61
[original]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L89-L102
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L23-L30
[ball]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Balance.lean#L27-L34
[move]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L32-L36
[discussion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/open.tex#L1-L4
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Main.lean#L14-L23
[rule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule.lean#L44-L57
[numbers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run.lean#L59-L75
