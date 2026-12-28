# Note 147 · Can the same input serve all the gates?

**Yes.** The [allocation proof][paper] of [Theorem 1.2][claim] fixes one set of disjoint purchases and one probability law before choosing the input. The distinction between all bits and *unsold* bits matters even at the theorem's exact numerical bounds.

## The quantifiers

For a dial of power $u$ requiring $r$ bits, an empty purchase leaves its scale zero. A purchase sets its scale to $u/20$ times the smallest absolute weight in the batch. At each input a dial contributes $(\ell^2+b^2)^u$ to the product weight, where $\ell$ is its signed margin and $b$ its scale. The [profit][profit] is the base-two logarithm of the sum of those product weights, minus the powers of all purchased dials. The all-empty allocation is feasible, so a maximizer exists. Ties pose no problem.

Fix **any** maximizer. For an unpurchased dial, rank the unsold bits by absolute weight. If fewer than $r$ remain, the dial cannot have $r$ heavy bits. Otherwise provisionally buy the first $r$, with minimum weight $a$ in absolute value. This is a *fixed* batch, even with ties. Its scale is $b=ua/20$. If $a=0$, the strict margin makes the bad event empty. Otherwise at least $r$ unsold bits have share at least $40/u$ exactly when the absolute margin is at most $b/2$. On this event the new input weight is at least $5^u$ times the old one. The sum of weights increases by a factor at most $2^u$, so the event has probability at most $(2/5)^u$ under the **original** law. The same argument works with the [widest bad margin][widest] used in Lean.

The provisional purchases may overlap. Each is compared separately with the original allocation by [changing just one dial][switch]. The [sum of the probabilities][union] is below one, giving a single input. The bound on purchases also uses that original law. Each sold bit contributes at least $2/3$ in expectation by the [reverse switch][reverse] and [dial rotation][rotation]. The [tensor estimate][tensor] bounds the sum of these expectations by four times total power. No input has to turn all sold bits at once. These two facts feed the [candidate count][count] and then the [common subcube][end].

## An example in which the purchase is essential to the estimate

Take $m=2^{23}$, $k=28^2$, $n=10^5mk$. The first batch size is $R=4{,}900{,}000$. Use $R$ core bits $x_i$, with sum $t$, and call the remaining bits $y$. Write $e$ for the sum of all bits divided by $16n$, and $f$ for the sum of the remaining bits divided by $16n$. Both lie in $[0,1/16]$. Test positivity of the following affine forms.

* Two targets use $q=1/2-t+f$ and $-q$.
* For $0\le j<m-2$, gate $j$ uses $10-11x_{j\bmod R}+2y_j-e$, indexing from zero.

All weights are nonzero. One target tests for an all-zero core. The other tests for a nonzero core. The other gates test $\neg x_{j\bmod R}\lor y_j$. All functions are distinct and nonconstant.

Let $S$ be the sum of the [powers][constants] for one gate. Compare any assignment with $t>0$ to the zero core at the same $y$. Start with all dials off. Each target's absolute margin ratio is at most $2t\le 2^t$. At least $t$ other gates have absolute margin ratio at most $17/159<1/8$, since each changed core bit is represented. All remaining ratios are at most one. The product weight ratio is therefore at most

$$
(2^t)^{4S}(1/8)^{2tS}=2^{-2tS}.
$$

Summing over nonzero cores gives at most $\sum_{t\ge1}(R2^{-2S})^t<1$ times the zero core's weight. Thus the zero core has probability above $1/2$. On that event both targets have $R$ heavy bits, since $|q|\le9/16$ and all core weights have magnitude one. **Skipping maximization** would therefore invalidate the small exception bound.

The first power is $u=4521$. Buying the entire core for either target multiplies its factor on the zero core by at least $5^u$, so even after the price $2^u$ this improves profit. Every other purchase includes a weight of magnitude $1/(16n)$ and has scale below every absolute margin, which is at least $7/16$. Removing such a purchase strictly increases profit. Since the two targets cannot both buy the core, there are exactly two maximizing allocations.

The same weight-ratio bound holds after either purchase because adding the same $b^2$ to both squared margins preserves their ratio upper bound whenever that bound is at least one. The unpurchased target still has a whole batch of heavy bits with probability above $1/2$, **all of them sold**. The exception bound in the proof counts only unsold bits and survives this example.

[Python](allocate.py) checks the parameter ceilings, endpoint inequalities and numerical certificates using integers and fractions. Run `python3 -I -B allocate.py | diff -u allocate.log -` for the [transcript](allocate.log). The general proof and the reduction to these inequalities are written arguments. The checker does not enumerate the cube or compile Lean.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/proof.tex#L68-L120
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/intro.tex#L24-L26
[profit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Allocation.lean#L68-L98
[widest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Allocation.lean#L208-L228
[switch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Allocation.lean#L114-L146
[union]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Parameters.lean#L136-L151
[reverse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Allocation.lean#L148-L206
[rotation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Dial.lean#L98-L138
[tensor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Turning.lean#L84-L105
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Candidates.lean#L91-L126
[end]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube.lean#L18-L43
[constants]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Parameters.lean#L15-L34
