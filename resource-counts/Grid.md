# Note 183 — What the grid and the two cost models guarantee

**I found no counterexample to either main theorem.** Two short descriptions need qualification. The fraction of rows retained is asymptotically *smaller* than the power named in a Lean comment. Also, the first row of the paper's cost table need not dominate over the full parameter interval immediately before the table. Both issues disappear in the inequalities actually used to derive the speedup. A [separate audit](Uniform.md) addresses the quantifiers in the baseline comparison.

## The retained fraction is strictly smaller asymptotically

The [parameter comment](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L21-L33) calls $n^{-\eta}$ the fraction kept. [Lemma 3.2(a)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/batches.tex#L24-L39) and [its formal counterpart](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L186-L204) give an upper bound of $2n^{-\eta}$. These are different assertions.

Take the paper's legal $\delta=1/2$, $m=1$. Then $q=n=256$, $\kappa=1/4$, $\mu=21845/2$. Every squared distance is an integer and the open window has half-width $1/8$. **All 65,536 ordered pairs are kept** and there are no nonempty batches. This is a legal full grid. For nonempty inputs the [Lean placement for general input sizes](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Computing.lean#L74-L99) instead uses $m=\lfloor\log_q |U|\rfloor+1$, so it need not use the same grid at exact powers of $q$.

For every fixed legal $\delta$, the per-coordinate random variable lies in $[0,(q-1)^2]$. Applying the paper's Hoeffding argument with this actual range gives

$$
\frac{|S|}{n^2}\le 2n^{-\eta'},\qquad
\eta'=\frac{\kappa^2}{2(q-1)^4\log q}
=\eta\left(\frac q{q-1}\right)^4>\eta.
$$

Consequently $|S|/n^2=o(n^{-\eta})$ as $m\to\infty$. Even a two-sided order estimate with this particular $\eta$ would be false. The one-sided upper bound the algorithm needs is sound.

The [cross-term indexing](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/algorithm.tex#L39-L54) gives an additional check on the informal size description. Put $D=n^2-|S|$ and let $L$ count nonempty batches. The number $C$ of ordered cross terms obeys

$$
\frac{D^2}{L}-D\le C=\sum_M |M|(|M|-1)\le n|S|\le 2n^{3-\eta'}
$$

whenever $L>0$. The lower bound follows by Cauchy–Schwarz. For each kept row $(u,v)$, fixing $u'$ uniquely determines the batch containing $(u',v)$ if that pair is dropped. It then determines its partner $(u,v')$ if one exists, by the [matching property](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching.lean#L19-L29). This proves the upper bound even without the midpoint formula. Since $L=O(n^{1+\delta})$, the lower bound is $\Omega(n^{3-\delta})$ for large $m$. The [phrase “nearly”](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/idea.tex#L56-L62) is informal. For fixed parameters the count is separated from $n^3$ by a power.

## Which cost dominates?

**Follow-up.** This comparison concerns the three displayed upper estimates. [Counting the actual grid labels and retained rows](../audit-dec27/grid183/README.md) shows that the kept product dominates the square-block charges throughout the interval, including the example below.

Write $\gamma=\omega-2>0$. The [cost table and following sentence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/idea.tex#L64-L77) give three exponent savings, in order,

$$
\eta(\delta)\gamma,\qquad \gamma-\delta,\qquad\gamma.
$$

The smallest saving is the bottleneck. Over the interval $0<\delta<\gamma$ immediately preceding the table, the first row dominates exactly when $\delta\le\gamma(1-\eta(\delta))$. For example, in the paper's illustrative regime $\gamma=1/4$, take the rational $\delta=(1-10^{-30})/4$. Then $4/\delta=16+t$ with $0<t<2^{-16}$. Convexity gives $1<2^t\le1+t$, hence $q=65537$. Since $\log q<17$,

$$
\eta(\delta)\gamma >
\frac{(\delta/2)^2\gamma}{34\,q^4}
> 24{,}000{,}000\,(\gamma-\delta).
$$

The **second** displayed cost dominates in that example. This comparison is conditional on the illustrative value, without asserting a value of $\omega$. More generally for any $0<\gamma\le1$, rational $\delta$ approaching $\gamma$ from below keep $q$ bounded and $\eta$ bounded away from zero, so the same ordering eventually occurs.

The [actual theorem proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/counting.tex#L3-L20) chooses $\delta\le\gamma/2$ and $\eta<1/2$. In that range the first row does dominate, and [Lean budgets both terms](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Algorithm.lean#L35-L47). For time, $\varepsilon=\eta\gamma/2$ and $\tau=\omega+\varepsilon/(2K)$ give the intermediate exponent $K\omega-3\varepsilon/2$. The remaining $\varepsilon/2$ absorbs logarithmic factors. The [numerical upper bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L63-L90) are actually on $\eta\gamma$, twice this time saving, subject to the displayed assumptions on $\gamma$. The comparison above concerns the displayed upper bounds and gives no lower bound on actual running time.

## What is counted

* **Input and sparsity.** A graph uses [one word per adjacency entry](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Definitions.lean#L31-L58), with a leading vertex count. [Length and scale](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Model/WordRAM.lean#L42-L73) are both $n^2+1$. All time exponents use the vertex count. The [detection lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Tests/Reading.lean#L43-L74) already works on sparse inputs. For $2\le k\le n$, take a complete core of $k-2$ vertices joined to all other vertices, leaving the others independent. The graph has $\binom{k-2}2+(k-2)(n-k+2)$ edges and no $k$-clique. Adding any one missing edge creates exactly one. The negative run must query at least one orientation for every missing pair, at least $\binom{n-k+2}2$ words. For fixed $k$ this is quadratic even under a promise including just these $O_k(n)$-edge examples. The argument depends on the adjacency encoding and gives no analogous list-input lower bound.
* **Field operations.** [Theorem 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/intro.tex#L23-L40) and [`AnyField`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Statements.lean#L21-L42) put $\varepsilon$ before $K,\tau,F$ and the multiplication hypothesis, with $\tau\ge2+\gamma$. [Constants in big O](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/batches.tex#L1-L7) need not be uniform across those choices. Circuits are size-specific. [Gates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/ArithCircuit.lean#L5-L32) charge binary addition, subtraction or multiplication, with free field constants. Both [matrix and clique specifications](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Definitions.lean#L60-L80) require equality on field inputs. For $n=1,k=6$ the sum is a product of 15 distinct variables. Squaring the first variable leaves all Boolean values unchanged over $\mathbb F_2$ while changing the polynomial. This distinction is [explicitly disclosed](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/README.md#L41-L54). The [integer-polynomial reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Definitions.lean#L82-L97) and [below-field-exponent polynomial result](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Operations.lean#L121-L140) supply stronger guarantees with their own hypotheses. The [triangle lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Triangles.lean#L74-L89) uses arbitrary rational weights. It does not establish a matching time lower bound on Boolean graphs.
* **Counting actual cliques.** The integer sum on graph weights is [exactly $k!$ times the answer](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Counting.lean#L23-L50). On the complete graph with six vertices it is 720, zero modulo two despite there being one clique. The graph algorithm uses integers and divides by the positive factorial. The field result has a weighted-sum target, so no invalid division in small characteristic follows.

## Reproduction

Run `python3 grid.py` and compare with [grid.log](grid.log). The [script](grid.py) checks both the all-kept grid and a grid with actual crosses. For $\delta=5/7$, $q=49$, $m=1$ and constant color, there are 29 two-pair batches and 58 ordered crosses. On restrictions of this grid the script independently expands every coefficient of the [main-minus-correction identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/algorithm.tex#L31-L71) at $(k,n)=(6,6),(9,3),(12,2)$. It also verifies the rational bottleneck comparison, all $2^{15}$ assignments to the 15 used entries in the monomial example (the full interface has 36 entries), and split graphs and their one-edge changes through ten vertices. The asymptotic arguments are written proofs. No upstream Lean rebuild is claimed.
