# Note 170 · How much depth does degree one buy?

**Finding 91 leaves Theorem 1.1 intact.** For a fixed prime, number of holes, rule constant and numerical size target above one, the degree-one proof can certify at most one extra layer of depth through [Theorem 11.1][explicit]. That one layer can matter even when the target grows faster than every polynomial. This is a difference in what the displayed estimate certifies. It gives no example of a shorter refutation.

## Check the reduction

[The paper][paper] uses degree one. The [upstream Lean proof][local] supplies degree two for a clause determined by one board vertex. [Definition 7.1][definition] bounds the multiplier and the substituted variable separately. For two distinct incident cells the product in the identity $1=(1-x_e)+x_e(1-x_{e'})$ is permitted, since its multiplier $x_e$ has degree one and a matching never contains both cells. For a row or column, the error $1-\sum x_e$ is exactly its unmatched indicator.

This also explains the [general repair](../../pigeonhole/Locality.lean). Group matchings by the partners they assign to a set $W$ of at most $r$ vertices. The clause failure indicator is constant on each group and vanishes when all those vertices are matched. In each remaining group, extract one unmatched indicator from its defining product. At most $r-1$ degree-one factors remain. This places the error in the test space at degree $r$ without multiplying by a second function of degree $r$.

* [Theorem 1.1][main] and [Theorem 11.3][other] use [one common estimate][fixed]. Restrict the board to the first $n+1$ rows for the functional principle and drop the functionality clauses for ordinary PHP. Retain the whole board for the onto principle. [Both constructions][rows] inspect one vertex per clause. For fixed $p,F,d$, [the resulting size bound][asymptotic] is $2^{\Omega(n^{\varepsilon_p/(d+1)})}$, with $\varepsilon_p=1/(6\log_2(p+2))$. Both choices of degree give a positive constant in this exponent.
* [Corollary 11.4][growing] chooses the rule constant before varying the depth. For every fixed $\gamma<\varepsilon_p$ and polynomial target $n^k$, the choice $t=\lceil 3(k+2)\log_2 n\rceil$ costs at most $n^{\gamma+o(1)}$ in the degree comparison when $\gamma\ge0$. Both degrees fit eventually. Negative $\gamma$ leaves no eligible depth for large $n$.
* [Corollary 11.5][many] covers all $n<m\le2n$. Write $b=m-n$ and $u=\lfloor n/b\rfloor\ge1$. The [block map][blocks] reuses one board in all $b$ blocks, with fixed pairs for the remainder. Every clause still looks at at most one vertex. The real ratio satisfies $n/b<u+1\le2u$. For $u$ below the asymptotic threshold, the formula has no empty clause and a refutation needs at least two symbols. Shrinking the common positive constant therefore covers even $m=2n$.

## A sharp comparison at the same target

Fix $p,n,C$ and a target $T>1$. Put $q=(p-1)t$. The numerical test at degree $c$ and depth $d$ is $Ccq^{d+1}<2^s$, with positive integer $a,s,t$ and $n\ge(7a(p+2)^s)^6$. Any choice attaining $\sqrt{p^t/(4n)}\ge T$ has $q\ge2$, since $q=1$ forces $p=2,t=1$. If degree one works at depth $d+1$, then

$$
2Cq^{d+1}\le Cq^{d+2}<2^s.
$$

Thus degree two works at depth $d$ with the same board and target. This comparison also holds after optimizing the board and $t$.

For sharpness in PHP and FPHP, take $p=2$ and any integer $C\ge1$. Choose $r$ with $C<2^r\le2C$. For positive integers $k,d$, set

$$
t=2^k,\qquad s=r+k(d+1),\qquad n=(7\cdot4^s)^6,\qquad T=\sqrt{2^t/(4n)}.
$$

Then $Ct^{d+1}<2^s\le 2Ct^{d+1}$. Degree one reaches $T$ at depth $d$. Degree two reaches it at $d-1$ and fails at $d$. Indeed any admissible board with surplus multiplier $a\ge1$ has exponent at most $s$, and any choice reaching $T$ requires at least $t$. No reoptimization helps. The preceding one-layer inequality also rules out degree one at $d+1$.

To make these targets substantial, take $d=\lfloor 2^k/k^2\rfloor$ and let $k$ grow. Then $L=\log_2 n=12s+6\log_2 7\sim 12\cdot2^k/k$ and $\log_n T=(2^k-2-L)/(2L)\sim k/24$. The depths approach $L/(12\log_2 L)$ in ratio, so this one-layer loss is consistent with [the printed claim][printed] for every **fixed** $\gamma<1/12$.

## Evidence and limits

I reran the [earlier replay](../../audit-dec27/locality170/README.md), including the finite comparison for $p=2,d=3,C=480$. The first board exponents where the estimate beats the input symbol count were 59 and 60 for degrees one and two respectively. The [prior review](README.md) traces degree two through the separation result. This check concerns the pigeonhole applications of the two rank estimates. It does not reprove those estimates.

[Depth.lean](Depth.lean) checks the one-layer inequality, strict crossing, maximal board exponent and exclusion of every larger choice of $t$. The real asymptotics above are a hand calculation. To reproduce the [arithmetic log](Depth.log) in this directory, run

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Depth.lean
~~~

[explicit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/bounds.tex#L6-L12
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/bounds.tex#L30-L36
[local]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds/Locality.lean#L91-L110
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/rank.tex#L18-L31
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Statements.lean#L20-L29
[other]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Statements.lean#L116-L130
[fixed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds.lean#L89-L112
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds/Pigeons.lean#L31-L50
[asymptotic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds.lean#L71-L85
[growing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds.lean#L114-L125
[many]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds.lean#L127-L167
[blocks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds/Pigeons.lean#L51-L89
[printed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/bounds.tex#L40-L54

### Conditional replay of the four conclusions

[assemble.py](assemble.py) reads the pinned declarations from Git, uses the [audit locality proof](../../pigeonhole/Locality.lean) and reruns the lower-bound reduction with $c=1$ at both applications. It takes the stated [small and large rank bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Statements.lean#L75-L89) as explicit hypotheses. The resulting [Lean check](Joint.log) covers the conjunction of Theorem 1.1, Theorem 11.3 and Corollaries 11.4 and 11.5, retaining the quantified statements. The run used cached compiled dependencies. To build those dependencies from the pinned checkout and replay, set SOURCE and AUDIT to the two absolute repository paths, then run

~~~sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake build FregeModP.LowerBounds.Pigeons FregeModP.Background.Formulas Shared.LinearAlgebra.GrowthTactic
out=$(mktemp -d)
python3 -B "$AUDIT/v1-audit/170/assemble.py" "$SOURCE" "$AUDIT" > "$out/Joint.lean"
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true "$out/Joint.lean" > "$out/Joint.log"
diff -u "$AUDIT/v1-audit/170/Joint.log" "$out/Joint.log"
~~~
