# Note 161 · How much does the choice of blocks matter?

**Theorem 1.3 covers every family of disjoint blocks.** Equal blocks in the abstract might suggest a simpler test. At the one-product threshold that test misses examples of logarithmic depth. The [paper’s definition][paper] and [formal definition][def] both use the stronger quantifier. We also recovered the stated parameter choices from the intermediate results and verified a smaller sufficient exponent in the second step.

## One omitted partition can change the answer

Fix **any** partition of the coordinates into $T\ge3$ nonempty blocks $P_1,\ldots,P_T$. Accept exactly the $T$ strings with ones on a single whole block and zeros elsewhere. A balanced OR of $T$ equality tests has depth at most $\lceil\log_2 n\rceil+\lceil\log_2 T\rceil+1$ using [binary gates][depth].

This function needs **exactly two products for the chosen partition and only one on every other choice of disjoint blocks**, allowing relabeling. The decomposition may depend on the blocks.

* A single product on $B_1,\ldots,B_T$ accepts at least the strings whose restriction outside each $B_i$ agrees with some accepted string. The witnesses can differ across $i$. Conversely these tests themselves are legal factors, so the only obstruction is an extra accepted string.
* For the chosen partition the zero string is extra. For an arbitrary family, if $x$ is extra, its $T$ witnesses must be distinct. A repeated witness agrees with $x$ off two disjoint blocks, hence everywhere. Thus all $T$ strings occur. At each coordinate at most one witness can disagree with $x$, so $x$ is the coordinatewise majority, zero. Each $B_i$ must then contain a whole corresponding $P_j$. Since the $P_j$ cover all coordinates, the two families coincide up to order.
* Any proper subset of the accepted strings has fewer than $T$ witnesses available. It needs at most one product by the same argument. Split the support into two such subsets for the upper bound.

For example, take six coordinates with blocks of sizes 4, 1 and 1. Every split into three pairs passes the one-product test, but the displayed split fails. [Blocks.lean](Blocks.lean) proves the characterization of when one product suffices for all such examples, using predicates for Boolean supports. Multiplication of bits is intersection. This example tests the quantifier at $\Lambda=0$. It does not challenge the much larger budget in [Theorem 1.3][claim].

In the actual proof [the sum lemma][sum] fixes an arbitrary family before combining the decompositions. [The block conversion][convert] takes that family and disjointness directly. Empty blocks make one product sufficient, since that factor can read everything. For $T>n$ this always happens. For the threshold $T=\lceil(\log_2 n)^c\rceil$ nonempty partitions exist eventually.

## Recovering the constants

The [upstream notes][limits] explicitly leave $C=11$ and the formulas for $c,\varepsilon$ unchecked. We traced the dependencies to see whether those choices work.

**The cost inequality admits $C=9$.** The [second step][convert] chooses an unspecified exponent to dominate the sum of three nonnegative costs. Substituting the [block parameters][params] and [phase lengths][phase] gives a polynomial $F(\ell)$ of degree eight and leading coefficient 14,406,400. In particular the two degree-eight contributions are 6,400 from the factor costs and 14,400,000 from stretching. For $b=14{,}406{,}401$ the independent [Lean proof](Cost.lean) verifies

$$F(b-1)>(b-1)^9,\qquad F(b)\le b^9,\qquad F(\ell)b^8\le F(b)\ell^8\quad (\ell\ge b).$$

Thus $b$ is the exact eventual cutoff for this inequality. The separate field and degree conditions in `eventually_fits` still have their own threshold. Use $C=9$ directly where the proof introduces its positive exponent, leaving the rest of [Proposition 6.4][steps] unchanged. This also works with $C=11$. This comparison does not establish the best possible exponent for the proposition.

**The paper’s final parameters follow.** Let $e\ge1$ be supplied by [the first step][steps] for the layered function. For any fixed integer $c>C(e+1)$ write $q=c-C$. With $K=\lfloor n^{1/10}\rfloor$, $\ell=\lceil\log_2 n\rceil$, choose

$$m=\left\lfloor(\log_2 n)^c/\ell^C\right\rfloor,\qquad h=\min\{j\ge1:m^j\ge K\}.$$

Then $m\sim\ell^q$, $m\ell^C\le T$, $m^h\le mK\le2^\ell$ eventually and $\ell^{Ch}\le K^{C/q+o(1)}$. The last estimate follows from $h\le1+\log K/\log m$. Since $\sigma\le nK^{-1/e}$, we get $\ell^{Ch}\sigma\le n^{1-(1/e-C/q)/10+o(1)}\le 2^\ell$ eventually. [Padding a zero-width view][sum] by one zero bit preserves the bound. The total logarithm of the number of products is at most

$$K^2+\ell^C(m^h+m\ell^{Ch}\sigma)\le n^{1-(1/e-C/q)/10+o(1)}.$$

Hence every $0<\varepsilon<(1/e-C/q)/10$ works. In particular the [paper’s pair][final] $c=C(2e+1)+1$, $\varepsilon=1/(21e+1)$ works with either exponent above and the formal first step’s $e$. This avoids equating the existential constants from two proofs. The [formal final selection][select] uses different slack.

The [main proof][main] discards the branching-program bound, uniqueness of the active summand and all side inputs. It uses the exact sum identity and the view-width bound. The [polynomial-size formula corollary][spira] uses De Morgan formulas. For arbitrary binary gates the same implication follows by splitting a tree with $L$ leaves at a subtree of between $L/3$ and $2L/3$ leaves. Descend to the larger child until the upper bound holds. Compute the subtree and the two contexts with that output fixed in parallel, then select the appropriate context. Each context simplifies to at most $L-\lceil L/3\rceil$ leaves by absorbing the constant into its parent’s gate, allowing unary operations. Equivalently one may fold a unary operation into the next gate or a leaf label. This gives logarithmic depth by induction.

## Verification

Run `bash run.sh /path/to/crypto-notes` from this directory. The [script](run.sh) uses [pinned source extraction](replay.py) for the actual cost expression and checks both [arithmetic](Cost.log) and [block characterization](Blocks.log) with Lean 4.34.1 and Std. The asymptotic substitution and the connection to the upstream proof are by hand. No full upstream build was run.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/intro.tex#L1-L29
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Definitions.lean#L19-L34
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Definitions.lean#L42-L61
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Statements.lean#L17-L23
[sum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Main.lean#L22-L35
[convert]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Blocks.lean#L62-L94
[limits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/README.md#L54-L64
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Blocks/Parameters.lean#L22-L47
[phase]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Degrees/Phases.lean#L22-L25
[steps]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Statements.lean#L74-L94
[final]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/statements.tex#L29-L37
[select]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Parameters.lean#L53-L64
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Main.lean#L37-L73
[spira]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Main.lean#L82-L96
