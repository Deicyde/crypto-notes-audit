# Note 211 · What happens to a product over the extension field?

**Theorem 1.1 covers the stated forms over every finite field.** We found no missing case. The return to the original field deserves care. In a shortest decomposition at the paper's exact field threshold, a single product can require **18 products** after projection. The proof budgets for that cost. This review used the pinned sources and an independent integer check, without a new Lean build.

## Definitions and endpoints

* The [paper][paper] and [formal statements][statements] quantify over $k\ge2$ and allow different dimensions for all $k$ slots. Over a finite field, finiteness of the underlying spaces is equivalent to finite dimension. A zero-dimensional slot forces the zero form, with bias one and both ranks zero.
* Each [product][defs] has two nonempty complementary groups. Their split can vary by summand. Writing $d=k-1$, the [map version][maps] takes values in the dual of the last space. Even a constant vector factor becomes a linear form on that last argument. The [translation][bridge] gives a genuine decomposition with as many terms as the map rank and preserves analytic rank. The reverse partition-rank inequality is unnecessary. [Attainment][main] excludes the empty-infimum failure in [finding 11][unary].
* With one argument free, a linear functional is zero or uniformly distributed on the whole field. Thus $\Pr[T=0]-\Pr[T=1]$ equals both the probability of a zero functional and the mean for **every** nontrivial additive character. [Positivity][bias] follows by setting a different argument to zero. The [short-sum conclusion][main] applies for every real $r$ with bias at least $q^{-r}$. Negative $r$ cannot satisfy this, and $r=0$ forces the empty sum.

## Testing the exact field threshold

Take $k=3$, $q=2$, $c=2k^2=18$, $K=\mathbb F_{2^c}$ and $Q=|K|=4^{k^2}$. On three copies of $K$ viewed as binary vector spaces, take

$$
T(x,y,z)=\operatorname{Tr}_{K/\mathbb F_2}(xyz).
$$

The [paper][finish] requires a binary linear projection $\pi:K\to\mathbb F_2$ fixing $1$. The ordinary trace kills $1$ because $c$ is even. It is nevertheless a nonzero functional, since its defining polynomial $\sum_{j=0}^{c-1}X^{2^j}$ has degree below $Q$. [Lean][down] uses a left inverse to the field inclusion, as required.

**Over the base field**, $\lambda(xyz)$ has partition rank $c$ for any nonzero binary linear functional $\lambda$. Expanding in the first argument gives the upper bound. If there were fewer than $c$ terms, choose a nonzero $x$ killing every singleton factor in that slot. Every remaining term has matrix rank at most one in $y,z$, yet $\lambda(xyz)$ is a nondegenerate pairing since multiplication by any nonzero element is invertible.

**After extending scalars**, the form becomes

$$
T_K=\sum_{j=0}^{c-1}L_j(x)L_j(y)L_j(z),
$$

where $L_j$ extends the binary linear map $a\mapsto a^{2^j}$ to a $K$-linear form. The identity holds on basis triples by the trace formula. The $L_j$ are independent, since any nontrivial relation would give a nonzero polynomial of degree below $Q$ vanishing on $K$. Thus the tensor is diagonal. Its rank is still $c$. If a decomposition has $a$ singleton factors in the first slot, their common kernel contains a vector with at least $c-a$ nonzero coordinates, by setting the free coordinates to one. The resulting diagonal matrix needs at least $c-a$ other terms.

**Project one term** on binary inputs. It becomes $\pi((xyz)^{2^j})$, of rank $c$ by the pairing argument since Frobenius is bijective. Projecting a dual vector coordinate by coordinate gives the same result because evaluation on a binary vector commutes with $\pi$. This proves the cost is sharp per term even in a shortest decomposition. The sum still has rank $c$ over both fields. Its bias changes from $b=(2Q-1)/Q^2$ to $b^c$, by testing $xy=0$ first in the field and then in each diagonal coordinate. The change of logarithm base preserves analytic rank here.

[The checker](descent.py) verifies all 5,832 coefficient triples and the pairing matrices at $x=1$ for the constant-coordinate projection. A smaller degree-two test enumerates all 4,096 triples over the extended field and [checks all three nontrivial character means](descent.log). Replay with `python3 -B descent.py | diff -u descent.log -`.

## Final dependency check

[Padding][pad] gives restrictions both ways. [Halving][half] bounds two expectations under the same distribution, which the [worst-ratio proof][repeat] combines without requiring a single draw meeting both estimates. [Finding 56][grid] has ample field size at every call. [Finding 61][entropy] distinguishes two conditional entropies. The [construction][construction] proves the lower bounds with the information [actually used][family].

For $q\ge4^{k^2}$, the large-field coefficient $d2^{d+2}$ is at most $k2^{k+1}$. For arbitrary $q$, [extension][up] of degree $c=2k^2$ and projection together cost at most $c^{d-1}c$, giving $c^{k-1}k2^{k+1}=(2k)^{2k}/k$. The [separate exponential bound][expo] uses $A=56$ uniformly. The condition $\operatorname{char}K>k$ enters the [polynomial corollary][poly] when dividing by $k!$. It imposes no restriction on the multilinear theorem.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/intro.tex#L9-L27
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Statements.lean#L17-L56
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Definitions.lean#L23-L49
[maps]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Multilinear/Maps.lean#L31-L53
[bridge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Forms/AsMaps.lean#L22-L46
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Main.lean#L15-L55
[unary]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/Specification-review.md#L79
[bias]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Forms/Bias.lean#L19-L56
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/finish.tex#L19-L46
[down]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Extension.lean#L91-L109
[pad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Multilinear/Tensors.lean#L17-L27
[half]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L67-L79
[repeat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Repeat.lean#L14-L64
[grid]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/proof-followups/finding-56/README.md#L1-L15
[entropy]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/tensor-rank/Sweep.md#L1-L14
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Family.lean#L75-L87
[construction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L86-L123
[up]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Extension.lean#L42-L89
[expo]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Multiplication.lean#L170-L190
[poly]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Consequences/Phases.lean#L26-L52
