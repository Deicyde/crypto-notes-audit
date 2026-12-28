# Note 216 · Does one coloring satisfy every edge bound?

**Yes. For the actual rule of Proposition 7.1 the trade strictly reduces the cut probability on every edge.** The saving proved below exceeds $e^{-2425}/512$, uniformly over cubic multigraphs and every common order of the vertices. Its size is negligible for the published constant.

The [paper][paper] and [Lean][statement] require a single random coloring that satisfies every edge bound. A separate coupling for each edge would leave a gap in [Theorem 6.4][use]. Even sharing all the random numbers can fail if each vertex processes them in its own order.

## Exact change at one step

Use one ordering of the finite graph vertices. A fiber consists of the Gaussian variables at **all** tree copies of one graph vertex and on the arcs leaving those copies. Fix the thresholds already used and the Gaussians in the later fibers. For adjacent tree vertices let $A,B$ denote their current red events, viewed as functions of the next fiber. Write

$$
a=\Pr(A\setminus B),\qquad b=\Pr(B\setminus A).
$$

Both replacements compare the same fresh uniform number with the respective red probabilities. The old disagreement is $a+b$. The new one is $|a-b|$, the length between the two thresholds. Thus the **exact decrease** is $2\min(a,b)$. Integrate over the fixed variables, then sum over the trades. Each red probability is preserved, even with any measurable restriction on the still unprocessed fibers. This last fact follows by multiplying the one-step equality by the indicator of the restriction before integration.

There is no division by the probability of an individual Gaussian assignment. [Lean redraws the fiber][redraw] in a fresh product sample and [integrates jointly measurable sections][joint]. It takes the fractional part of a threshold, agreeing with the paper on $(0,1)$ and preserving constant events for every real input. The [list of trades][order] processes its tail first, but the [same fixed list][common] is used for every event. Renaming sites within fibers leaves the resulting event unchanged. In particular, [the proof identifies different lifts][lifts] before it bounds the cut of an arbitrary edge of this one coloring. Summing the edge bounds requires no independence between edges.

## Why equality is impossible for the published rule

Take a lift $uv$ of any edge, even a loop. Consider the trade at the graph vertex below $u$. Two Gaussian sites in this fiber are $Z_u$ and $Z_{u\to v}$. In the [truncated rule][field] they shift the two endpoint fields separately, with respective coefficients $1/8$ and $3/64$. The arc from $u$ to $v$ cannot occur in any incoming branch at $u$ on the tree. Among the vertex fields, only the one at $u$ uses $Z_u$. All other lifts, including lifts of the same graph vertex, have distinct site variables.

Within the current fiber select the event

$$
E_+=\{24\le Z_u\le25,\ -65\le Z_{u\to v}\le-64\},
$$

and let $E_-$ reverse both signs. Their common probability $s$ exceeds $e^{-2425}/8$ by bounding the Gaussian density below on the unit square. These events have that same probability for every fixed choice of previous thresholds and later Gaussians.

In the original tree rule, on $E_+$ the field at $u$ receives a shift of at least $3$ and the one at $v$ a shift of at most $-3$. The remaining terms are centered Gaussians independent of the selected sites, each with variance at most $3+1/64$. Indeed, for each incoming arc the [series][series] has variance at most $\sum_{j\ge0}\tau^2(1-\tau^2)^j=1$, and the three incoming branches are disjoint. A field beyond $\pm115/64$ [forces its color][pins] regardless of the 241 rounds. With $z=11/16$,

$$
\frac{3-115/64}{\sqrt{3+1/64}}>z,\qquad
\Pr(0<Z<z)>\frac{199}{500}(z-z^3/6)=:g
$$

for a standard Gaussian $Z$. This uses $\pi<22/7$ and $e^{-x^2/2}\ge1-x^2/2$. Thus each desired color has conditional probability at least $1/2+g$. On $E_-$ the same estimates hold with colors exchanged.

These **individual** bounds still hold after all earlier trades, averaged over their thresholds and the remaining randomness, because $E_\pm$ only involve unprocessed sites. Define $J_+$ on the fixed variables of the current step as the chance of red at $u$ and blue at $v$ when the current fiber is sampled subject to $E_+$. Define $J_-$ analogously with both colors and signs reversed. A union bound gives $\mathbb E J_+,\mathbb E J_-\ge 2g$. We never assume preservation of a joint color law. Pointwise $a\ge sJ_+$ and $b\ge sJ_-$. Consequently this step alone saves

$$
2\mathbb E\min(a,b)\ \ge\ 2s\,\mathbb E(J_{+}+J_{-}-1)
\ \ge\ 2s(4g-1)\ >\ e^{-2425}/512,
$$

since $4g-1=5087/614400>1/128$. Other steps cannot increase disagreement. This applies to [the finite rule Lean uses][actual], independently of the numerical integration certificate. The [final deduction][main] only requires the weak inequality.

## An order error the test would catch

Consider a radius-one rule that colors a vertex red when its Gaussian sign agrees with the majority of its three neighbors' signs. This is a [permitted rule][local]. Given the two endpoint signs of a tree edge, the two red events are conditionally independent. Both probabilities are $3/4$ when the signs agree and $1/4$ otherwise. The tree cuts the edge with probability $3/8$.

On the complete graph on four vertices, processing each center first makes it red exactly when its own uniform number is below $1/2$. Every edge is then cut with probability $1/2$. With one common order, the six edge probabilities are $1/4$ on the three edges touching the first vertex and zero on the others. The [check][code] verifies all 24 orders directly on the four signs. The failure with separate orders is a control for the test. Neither source uses that procedure.

## Reproduction and limits

The [script][code] also checks all $2^8$ rules on a center sign and a count of positive neighbor signs. Across one lifted edge there are six tree signs. Their graph owners have 17 possible patterns up to naming exterior vertices and ordering each pair of other neighbors, keeping the ends ordered. For a non-loop, the two spare half-edges at either end must use loops in pairs, additional edges between the ends must match, and each exterior vertex takes at most three incidences. These conditions suffice. Take two copies of the partial graph and join corresponding deficient vertices across copies with enough parallel edges to fill their degrees. A loop has just one pattern.

For $r$ signs of one owner, each fixed section of a red event becomes an initial segment of $2^r$ equal threshold intervals. Sorting the 64-bit masks this way checks the exact loss and both marginals at every step. All 325,632 combinations of pattern, rule and common order pass. In 436 pattern and rule pairs some separate orders exceed the tree probability. The script also checks the rational estimates above. The continuous argument is a written proof. The finite enumeration covers this sign subclass only.

~~~sh
python3 -B fibers.py | diff -u fibers.log -
~~~

See [the recorded output](fibers.log).

[code]: fibers.py
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L14-L39
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L23-L30
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L75-L102
[redraw]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Threshold.lean#L29-L47
[joint]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Threshold.lean#L56-L79
[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Trade.lean#L23-L33
[common]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Trade.lean#L65-L102
[lifts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L28-L66
[field]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Definition.lean#L16-L55
[series]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L18-L28
[pins]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Messages.lean#L23-L28
[actual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule.lean#L44-L57
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L104-L131
[local]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Definitions.lean#L64-L78
