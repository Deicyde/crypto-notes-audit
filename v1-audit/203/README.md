# Note 203 · A family with linearly many edges

**Finding 96 concerns the description of Theorem 5.3(b).** The [comment above `LogarithmicGirth`][stmt] says that $m$ is proportional to the logarithm of the number $M$ of edges. On inputs admitted by the Lean statement, **$M$ can grow only linearly in $m$**. For example, $m=1023$ gives $M=2048$ and incidence girth $4096$. The displayed inequalities are true. The [paper][paper] excludes this family.

[Finding 10][prior] concerns a different issue. The two ways of counting incidences can change the expansion test even on connected, regular examples. The extra algebraic hypotheses in the expansion and distance theorems rule those examples out.

## Exactly how many edges?

Fix $F=\mathbb F_2$, $s=2$ and the injective directions $(0,1)$. There is no nonzero-direction requirement in [the formal proposition][stmt]. Its size lower bound becomes $1\le M$. This alone would only show that the bound is inconclusive. We can count the [constructed group][group] exactly.

Let $a,b$ be the two nonidentity steps in the definition of the group, and $r=ab$. Each generator squares to the identity because its matrix is $I+zZ_i$ with $Z_i^2=0$ in characteristic two, and its counter has order two. In $F[z]/(z^{m+1})$ the matrix of $r$ is $I+X$ where

$$
X=zU+z^2 Z_0 Z_1,\qquad
U=Z_0+Z_1=\begin{pmatrix}1&0\\1&1\end{pmatrix}.
$$

For $1\le j\le m$ the degree-$j$ coefficient of $X^j$ is $U^j$, which is invertible. For $j>m$ we have $X^j=0$. Repeated squaring gives $(I+X)^{2^k}=I+X^{2^k}$. The first power of two at which this becomes the identity is the exact order of the matrix, since the order divides that power. The two counters of $r$ form the vector $(1,1)$ of order two. Therefore

$$
L=\operatorname{ord}(r)=\max\{2,2^{\lceil\log_2(m+1)\rceil}\},\qquad M=2L.
$$

Indeed $ara=r^{-1}$ and $b=ar$, so each word reduces to $r^i$ or $r^i a$. The families are disjoint because the two counters agree on the first and disagree on the second. This also handles $m=0$.

Each coset of either step contains two group elements. Each group element meets one coset in each part. The [incidence graph][defs] is connected since the steps generate the group. It is a finite simple graph of degree two throughout, hence a single cycle. It has $M$ group elements and $M$ cosets, so its girth is exactly $2M$. In particular, $2m<2M$ holds with room to spare.

At $m=2^k-1$ for $k\ge1$, the exact relation is $\log_2 M=k+1$. There is no fixed $C$ with $m\le C\log_2 M$ along this sequence. If “logarithmic girth” means **at least** a constant times $\log M$ for a fixed field, that weaker reading holds. The two-sided comparison for $m$ fails.

## What survives?

* The [paper's setup][setup] requires extension degree at least $s\ge2$ and nonzero distinct directions. Each condition independently rules out this example. For any fixed $q>2$ and $s$, the [formal bounds][stmt] give $\lfloor m/2\rfloor\log(q-1)\le\log M\le(3m+s)\log q$. They give both directions as $m$ grows. Qualify the comment with **fixed field of size greater than two** or keep just the inequalities.
* [The proof][girth] uses the counters for regularity and the absence of short relations for the cycle and size lower bounds. It never divides by $\log(q-1)$. The [three-part example][example] uses only the girth component at $q=512$. The example satisfies all four conjuncts, including the upper bound since $M\le4(m+1)\le 2^{3m+2}$.
* The [rate statements][rates] also survive here. In the [code definition][code], the only possible factors are $(1,2)$ and $(2,1)$, so each power map on the counters is the identity. A local degree zero forces equality on each pair in its part. A positive degree allows any binary pair. With zero, one or two constrained parts the dimensions are $M,M/2,1$, respectively, by connectedness in the last case. These give the claimed upper bounds for both degrees below two, since $M\ge4$. In the hereditary lower bound both [offsets][offsets] are at least two, so every local check there is unrestricted. The paper requires both factors greater than one.

## Can finding 10 actually flip the expansion test?

Yes for the bare [hypergraph record][defs]. In both parts take the same 17 edges, labeled $B=\{b_0,\ldots,b_7\}$ and $X=\{x_0,\ldots,x_8\}$. Give all edges in $B$ the range $A=B\cup\{x_0\}$. Give $x_j$ the range

$$
R_j=(X\setminus\{x_{(j+1)\bmod9}\})\cup\{b_{j\bmod 8}\}.
$$

Use any bijection from $\mathbb F_9$ to each assigned range taking zero to the edge itself. This satisfies `IsRegular`. The directed steps connect all edges. One can reach $x_0$ from $B$, reach any $x_j$ within two further steps and reach each $b_i$ from $x_i$.

Select just the two tagged copies of $A$. Among 20 vertices they form a fraction $1/10$. At $q=9$ and $\mu=2\sqrt q=6$, the right side of `Expands` is $6.9$. Counting the designated vertices gives eight edges, so the left side is $8$ and the test fails. Counting **all** neighbors in the incidence graph gives zero edges in that set. In fact the modified test passes for every nonempty selection. If $r$ pairs of copies of $R_j$ were selected, at most $r$ edges from $X$ and at most $r$ edges from $B$ could have all their neighbors selected. Each $b_i$ needs both copies of $R_i$. Thus $2|E(S)|/|S|\le2$. This comparison changes only the containment predicate, keeping the displayed factor two.

The obstruction is absent in [Theorem 4.1 and Corollary 4.2][exp]. For an [additive line action][add], moving by $t$ and then by $u$ is moving by $t+u$. Translation permutes the parameter field, so the new line has exactly the old range. The zero step also puts each edge on its own line. All incidences therefore agree with the designated vertices. Translating the parameter preserves polynomial degree as well.

The [square-zero and twist lemmas][twist] supply additivity because each twist exponent divides the field size and is a power of the characteristic. [Covers and components][add] inherit it. The [expansion proof][distance] uses it on the cover and passes through expansion by volume on the original graph. The distance proof explicitly uses additivity without requiring regularity. The [girth proof][girth] gets additivity directly from the untwisted steps. In the example the line at $x_0$ differs from $A$ although $x_0\in A$, violating exactly this law.

## Reproduction and limits

* [Independent Lean lemmas](Binary.lean) · [Axiom output](binary.log). In a Mathlib environment for Lean 4.34.1 run `lake env lean -j1 -DautoImplicit=false Binary.lean`. They prove the squaring identity, the group upper bound from the two involutions, the combined bound for a faithful representation, and the growth comparison for arbitrary natural number constants. To apply the representation lemma, adjoin two triangular blocks with upper right entries given by the counters and ones on the diagonal. Subtracting the identity makes the counter blocks square-zero. For $m=2^k-1$ and $k\ge1$, the whole difference has $2^k$th power zero. The identification with the source, exact lower bound and graph arguments above are written proofs. These lemmas do not import the upstream project.
* [Finite checker](check.py) · [Output](check.log). Run `python3 -B check.py | diff -u check.log -`. The checker constructs the group by multiplication, walks the entire incidence cycle and tests all four degree pairs at 49 truncation levels. It also checks the 17-edge example over all 1,023 nonempty paired selections. Unpaired vertices can only lower the excess over $q|S|/|V|$, and a selection with no pair counts no edge.

[prior]: ../../Specification-review.md#other-places-where-the-exact-wording-matters
[stmt]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Statements.lean#L135-L141
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/tex/girth.tex#L5-L33
[group]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Definitions.lean#L163-L196
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Definitions.lean#L55-L104
[setup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/tex/girth.tex#L5-L21
[girth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Girth.lean#L83-L88
[rates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Statements.lean#L129-L146
[code]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Definitions.lean#L198-L204
[offsets]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Definitions.lean#L123-L128
[exp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Statements.lean#L110-L125
[add]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Hypergraph.lean#L43-L82
[twist]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/SquareZero.lean#L30-L53
[distance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Distance.lean#L75-L107
[example]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Examples.lean#L108-L122
