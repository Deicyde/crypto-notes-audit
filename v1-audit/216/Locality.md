# Note 216 · When do the colors become independent?

**The transfer creates dependence at two distances where the tree colors are independent.** For the [rule used in Theorem 1.1][main], set $n=2^{18}$, $k=241$ and $R=n+k=262385$. The following cutoffs are exact for red indicators before any rebalancing.

| Construction | Strictly positive covariance | Independent |
| --- | --- | --- |
| Truncated rule on the tree | Distance at most $2R-2$ | Distance at least $2R-1$ |
| [Transferred coloring][transfer] on a cubic multigraph, in any fixed order of trades | Distance at most $2R$ | Distance greater than $2R$, including separate components |

For example, join corresponding vertices of two cycles of length $2^{524999}$. This connected simple cubic graph has exactly the [required order][size]. Two vertices on one cycle separated by 524,770 steps are positively correlated, even though their lifts in the tree are independent. The same holds at 524,769 steps. **The proof uses the correct cutoff.** Both the [paper][written] and the [formal balance step][balance] invoke independence only beyond $2R$. The result concerns this construction. It gives no lower bound on the size of the covariance or the error in the bisection bound.

## Can one Gaussian at the outer boundary actually matter?

Yes. Root the tree at the vertex whose color we read. The [paper][paper] and [Lean][site] assign each arc to its tail. In the [truncated field][field], a Gaussian on an arc points toward a target if the path from its tail to that target starts with the arc. Its coefficient at a target $h$ steps away is $\tau\beta^{h-1}$ if it points toward the target and $1\le h\le n$, and zero otherwise. This follows by expanding the nonbacktracking recursion on the tree. The [message and color formulas][messages] in the [actual recursion][rule] are symmetric in the incoming branches. Along with the field sums this permits the three directions to be permuted differently at each vertex, as in [Lean's automorphism argument][sym]. The [radius proof][radius] uses the labels through depth $k$.

Every one of these labels can change the answer. To switch the label at a chosen target between $-1$ and $+1$, use only unpinned labels.

* In a side branch give each nonleaf one child of each sign. Every vertex sends its own sign toward the root at the required round, starting with $\Psi_s(0,0)=s$ and continuing with $\Psi_s(1,-1)=s$.
* Give the target such children if it has any below it. At every intermediate vertex on the path to the root, use label $+1$ and a side message $-1$. Then $\Psi_1(s,-1)=s$ for either sign $s$.
* Give the root label $+1$ and its other branches messages $+1,-1$. All three edge scores equal $1+s$. The color is red exactly for $s=1$. If the target is the root itself, use incoming messages $+1,+1,-1$ with the same result.

With all arc noises zero, vertex noises $\pm8$ realize fields $\pm1$. Thus any vertex noise through depth $k$ can matter. For **any inward arc** whose tail has depth $1\le d\le R$, choose the ancestor at depth $\min(d-1,k)$ as target. Set its vertex contribution to $-0.0319$, the [middle threshold][field]. Vary only that arc noise from $-1$ to $+1$. The target crosses the threshold. Every other field changes from its baseline by at most $\tau=3/64$, preserving all its labels. Both configurations have strict margins. Since the variables used are finite in number, resampling this single coordinate changes the answer with positive probability.

## Why compression preserves relevance

Write $F$ for the tree red indicator. It is nondecreasing in every Gaussian by positivity of the coefficients and monotonicity of the message and color formulas, including in the label. For each coordinate $Z$ exhibited above, the construction implies $\mathbb E[FZ]>0$. Indeed, for an independent redraw $Z'$ and the corresponding $F'$ with the remaining variables fixed, $2\mathbb E[FZ]=\mathbb E[(F-F')(Z-Z')]$. The integrand is nonnegative and sometimes strictly positive.

Fix a vertex $w$ of the graph. By [lifting shortest paths][ball], every graph vertex $x$ within distance $R$ of $w$ has a lift owning such a coordinate for the color of a lift of $w$. Use the vertex noise at depth zero and an inward arc otherwise. Consider the [sequence of trades][trades] that replaces each group of Gaussians by one uniform. Each step preserves the expectation of the red indicator multiplied by any integrable function of the other active coordinates, by integrating over the replaced group and the new uniform first.

Until the trade for $x$, the positive expectation against $Z$ therefore persists. Let $p$ be the probability of red just before this trade, integrating over the group for $x$ alone. We must have $0<p<1$ with positive probability. Otherwise the indicator would equal $p$ almost surely, giving zero expectation against the independent centered $Z$. The [threshold test][settle] on the support of the uniform now gives

$$
\mathbb E[(1/2-U_x)\mathbf 1_{U_x<p}]=\tfrac12\mathbb E[p(1-p)]>0.
$$

All later trades preserve this expectation. Thus the final conditional mean given $U_x$ is nonconstant. It is nonincreasing on $(0,1)$ because averaging and thresholding preserve the direction of monotonicity in earlier uniforms. Every vertex inside the graph ball really matters. Variables outside it are [unused][transfer].

## From one shared coordinate to the two cutoffs

Two bounded functions monotone in the same direction in each of finitely many independent coordinates have nonnegative covariance. For one coordinate, twice the covariance equals the expected product of the two changes on an independent redraw. Induct by conditioning on one coordinate and applying the covariance decomposition. If that coordinate gives **both** functions nonconstant conditional means, their covariance is strictly positive. Indeed, select low and high values separating each mean on two positive-probability tails. The two lower tails are nested, as are the two upper tails. Independent draws in their respective intersections strictly separate both means. The remaining conditional covariance is nonnegative. This argument does not require both outputs to change for the same fixed assignment of all other inputs.

For the graph, the two balls share a uniform exactly through distance $2R$. On the tree through distance $2R-2$, choose a midpoint vertex of the path and an arc entering it from a neighbor off the path. That arc points toward both roots from distance at most $R$, so the strict test applies. At distances $2R-1$ and $2R$ every possible common owner lies on the path, at depth at least $R-1>k$ from each root. Its vertex noise is unused, and the only possible arcs point in opposite directions. The Gaussian sets are disjoint. Beyond $2R$ even the owner sets are disjoint.

## Reproduction

[The exact check](locality.py) tests all message and color inputs for monotonicity and symmetry, all 242 target depths via the side branch recurrence, and 240 smaller tree support comparisons. It also checks all 168 increasing events on four fair bits with three groups of sizes two, one and one, in all six trade orders, including all ordered event pairs. See the [log](locality.log). These finite checks supplement the written proof. They do not simulate the full tree or rebuild Lean.

~~~sh
python3 -B locality.py | diff -u locality.log -
~~~

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Main.lean#L16-L23
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L43-L66
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L9-L19
[balance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L89-L102
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L8-L10
[site]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Definitions.lean#L46-L72
[field]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Definition.lean#L16-L43
[messages]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Messages.lean#L15-L28
[sym]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Local.lean#L69-L102
[radius]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Local.lean#L117-L145
[ball]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Cover.lean#L88-L118
[trades]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Trade.lean#L23-L33
[settle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Threshold.lean#L15-L34
[written]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L52-L61
[rule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Definition.lean#L45-L55
