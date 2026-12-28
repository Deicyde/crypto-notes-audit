# Note 211 · Can reducing the grid change the solutions?

**Yes. Both dimensions in Lemma 5.2 can drop at every point of the field.** But the [smaller-grid repair](../../findings-56-58/Rank.md) still proves both printed bounds over the full stated range. The smaller space needs only half the allowed error, and this factor is sharp for that space. Finding 56 remains a [disclosed restriction][scope] on the upstream Lean lemma. Neither part of Theorem 1.1 loses any fields.

## Why the smaller cutoff works

In [the paper][lemma] the even cutoff $B$ can equal the field size $Q$. The [Lean theorem][formal] requires $2B\le Q$. One cannot simply invoke it again with $C=B-2\delta$, where $\delta$ bounds the degree per variable. Its degree hypothesis could then fail. For instance, $d=\delta=\eta=1$ and $B=Q=4$ give $C=2$, so $4d\delta>\eta C$.

Instead use the [product count][products] directly. For [the stated $d\ge1$][setup], choose $\delta=\lfloor\eta B/(4d)\rfloor$. Then $C$ is even, $C\ge B/2>0$ and $C+\delta\le Q$. Write $N_b$ for the polynomial solutions with degree below $b$ in each variable and $\rho$ for the mean evaluated rank. For $n$ columns the count gives

$$
\frac{\dim N_C}{C^d}\ge n-\left(1+\frac{\delta}{C}\right)^d\rho.
$$

Set $X=C+\delta$. Bernoulli's inequality gives $(C/X)^d\ge1-d\delta/X$. Since $2(d+1)\delta\le B$, we have $2(X-d\delta)\ge B$. Consequently

$$
(X/C)^d\le 1+\frac{d\delta}{X-d\delta}
\le 1+\frac{2d\delta}{B}\le 1+\frac{\eta}{2}.
$$

[Grid averaging][average] and [interpolation][interp] give lower bounds $\dim N_C/C^d$ and $2^d\dim N_C/C^d$ for the expected dimensions of ordinary values and jets, respectively. A jet records every square-free coefficient after substituting $\alpha+e$ with $e_i^2=0$. By [the definitions][spaces], each image of $N_C$ lies in the corresponding image of $N_B$ at every point. This proves both claims, including when $\delta=0$ or $B=Q$. The [stronger estimate for the full space](../../tensor-rank/Grid.md) is compatible with this result.

## Equality with a real loss of solutions

Let $d=\eta=1$, $B=4\delta$ for any positive integer $\delta$, and $Q\ge B$. Impose two equations on five coordinates,

$$
t^\delta f_0=f_1,\qquad t^\delta f_1=f_2,
$$

leaving two coordinates free. Columns 1 and 2, numbered from zero, give a triangular minor of determinant one. The rank is always two. The constrained triple must be $(g,t^\delta g,t^{2\delta}g)$.

* At $C=2\delta$ only $g=0$ works. The free coordinates give dimensions 2 and 4 for values and jets. These equal $5-(1+\eta/2)2$ and twice that quantity. Any smaller uniform multiplier of $\eta$ fails for both claims at $C$.
* At $B$ any $g$ of degree below $2\delta$ works. The first coordinate permits arbitrary value and slope, so the dimensions rise to 3 and 6.

Over four elements with $\delta=1$, the triple $(t^2,t^3,t)$ passes every point test although the second equation fails by $t^4-t$ as a polynomial. The distinction matters even in this sharp example.

A second example over eight elements uses five successive equations with multiplier $t_1t_2$ and five free coordinates. At cutoff 6 the initial $g$ must be constant. At cutoff 8 it can have degree below three in each variable. Ordinary dimension stays at 6, while jet dimension rises from 21 to 24 at all 64 points. This also tests the mixed coefficient of $e_1 e_2$.

## Why the main proof survives

The [paper][sampling] and [Lean][law] sample uniformly from the full solution space. Substituting the smaller space in the experiment could change its law. The argument above only bounds dimensions inside the original space. [The single direct call][call] uses the two bounds separately for fixed supported histories, then averages.

Moreover, the [actual cutoffs][degrees] are $B_i=2(d^2 2^{d+5})^{d-1-i}$ with indices starting at zero. The [degree comparison][room] gives $d^2 2^{d+5}\le4^{d+3}$, hence $64\cdot 2B_i\le4^{(d+1)^2}$. Equality is possible at $d=1$, but then there are no later arguments and the entry degree is zero. The sharp example above cannot occur there. [Halving][half] and the [large-field proof][large] assume this field threshold. The [general bound][all] and the [exponential variant][exp] first extend the base field by degree $2(d+1)^2$, reaching the threshold even from two elements. Thus [all three conclusions][main] already use the original, stricter lemma within its scope.

## Reproduction

Run the following in this directory and compare [the Lean output](Smaller.log) and [the rank calculations](chains.log).

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Smaller.lean
python3 -B chains.py
~~~

[Smaller.lean](Smaller.lean) proves the cleared arithmetic inequality and checks equality. [The independent calculation](chains.py) computes polynomial and point-table ranks by binary elimination over bases of both fields. It computes the dimension of each evaluation $E$ on the polynomial kernel as $\operatorname{rank}(L,E)-\operatorname{rank}(L)$ on coefficient vectors.

We reproduced [the earlier cutoff proof](../../findings-56-58/Cutoff.log), [the four-element enumeration](../../findings-56-58/grid_cutoff.log), [the full-grid tests](../../tensor-rank/grid.log) and [8,128 schedule checks](../../proof-followups/finding-56/parameters.log), including the optional source scan. The general linear-algebra argument and dependency trace are by hand. This review did not rebuild the upstream Lean project.

[setup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/prelim.tex#L1-L5
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/solutions.tex#L18-L29
[scope]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/README.md#L61-L62
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L107-L115
[spaces]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L24-L42
[products]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L82-L105
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L60-L75
[interp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/Interpolation.lean#L98-L116
[sampling]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L23-L35
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L35-L45
[call]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L86-L123
[degrees]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Degrees.lean#L11-L18
[room]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Degrees.lean#L46-L64
[half]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L29-L36
[large]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Repeat.lean#L26-L45
[all]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Repeat.lean#L47-L64
[exp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Multiplication.lean#L170-L190
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Main.lean#L15-L31
