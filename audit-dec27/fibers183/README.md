# Note 183 · The two colorings disagree on nearly every pair

[Finding 94](../../v1-audit/183/Greedy.md) gave one size where the first-fit loop in the Lean proof produces at least 60,687 batches forbidden by the paper’s coloring rule. **For every fixed rational parameter $0<\delta<1$, the disagreement affects a fraction tending to one of all ordered pairs.** This holds for every vertex order and every embedding used to restrict the grid. It also changes the number of nonempty batches by a polynomial factor for every such parameter, with a stronger estimate in the range used in Theorem 1.1.

**The main theorems survive.** [Lemma 3.2(c)][paper] requires that crossing two distinct pairs in one batch produces a kept pair. Both colorings ensure that property. The [Lean proof of the correction identity][identity] uses precisely that implication. The analysis below concerns the displayed first-fit algorithm. The [existence statement][restrict] allows other proper colorings.

## What differs

Fix $q=\lceil2^{4/\delta}\rceil$, $\kappa=\delta/2$, $m=\lfloor\log_q n\rfloor+1$ and $d=\lceil\kappa m\rceil-1$. Here n is the number of points being embedded, before padding. Write $N=q^m$, so $n<N\le qn$. The [grid][grid] consists of m digits in base q. In particular $q^\kappa\ge4$.

An ordered pair $(u,v)$ outside a central distance window is called **kept**. The other pairs are **dropped** and partitioned by the label

$$
(u+v,\ \|u-v\|^2,\ \chi(u)).
$$

[The paper][paper] requires distinct first endpoints of one color to differ in at least $\kappa m$ coordinates. It follows that deleting **any d coordinates** of u still distinguishes every pair in a batch. Indeed, the remaining digits determine u within the batch, and the sum then determines v.

The [Lean graph][near] only joins distinct points at squared distance below $\kappa m$. Its [first-fit loop][loop] can assign the same color to two points differing in few coordinates. We quantify the consequence on the actual batches.

## An exponentially large set of indistinguishable pairs

Fix any d coordinates to erase. Call them the prefix and the remaining ones the suffix. In each batch subdivide the pairs by the suffix of u. This also fixes the suffix of v, since their sum is fixed. Call one such group a fiber.

**For all but $o(n^2)$ of the n² pairs, the pair is dropped and its fiber has more than $(101/100)^m$ members.** This count includes the pair itself. The bound is uniform over the choice of erased coordinates, with the exceptional set allowed to depend on that choice. In the paper every fiber has size at most one.

### How many colors can the loop actually use?

A vertex of degree h gets a color between zero and h. At most h values are forbidden, even when the loop consults unvisited neighbors initialized to zero. The [listed wrapper][listed] renumbers vertices and the [loop proof][while] iterates the displayed updates. Thus the number of colors used is bounded by the largest closed neighborhood.

This neighborhood lies in the integer displacement ball of squared radius d. Bound the number of displacements by giving a displacement of squared length z the weight $3^{d-z}$, at least one inside the ball. Ignoring the grid boundary only increases the count. A single coordinate contributes at most

$$
1+2/3+2\sum_{j\ge2}3^{-2j}=61/36,
$$

because $j^2\ge2j$ for $j\ge2$. Hence at most $P=3^d(61/36)^m$ colors occur. The count concerns colors actually used. The label type can reserve more.

### Counting small fibers

Fix both suffixes and the prefix sum vector s. A one-digit sum j has multiplicity $c_j$ in the list $1,2,\dots,q-1,q,q-1,\dots,1$. At most $C_s=\prod_i c_{s_i}$ ordered pairs can occur, even before restricting to the embedded points. The only label entries still free are the distance and color. There are at most $M=(q^2m+1)P$ choices.

Put $L=(101/100)^m$. In the integer checks we round L and M down before multiplying. The number of pairs in fibers of size at most L with this key is at most

$$
\min(C_s,LM)\le \sqrt{C_s LM}.
$$

Sum over all prefix sums and at most $q^{2(m-d)}$ choices of suffixes. Writing E for the total number of dropped pairs in small fibers gives

$$
E\le q^{2(m-d)}\sqrt{LM}\left(\sum_j\sqrt{c_j}\right)^d.
$$

The one-digit sum is at most $4q^{3/2}/3$. For a direct proof, put $a=\sqrt{i+1}$ and $b=\sqrt i$. Then $4(a^3-b^3)-3(a+b)=(a-b)^3\ge0$. Sum for $0\le i<q$. The integer Lean calculation uses the slightly weaker factor $267/200$ to allow upward rounding.

Using this weaker factor and $q^d\ge4^m/q$ gives

$$
(E/N^2)^2\ \le\ q(q^2m+1)
\left(\frac{101\cdot61}{100\cdot36\cdot4}\right)^m
\left(3(267/200)^2\right)^d .
$$

The square of the product of the last two factors is bounded by $(49/50)^m$ since $2d\le m$. Thus $E=o(n^2)$. The [kept count][kept] is at most $2N^{2-\eta}=o(n^2)$, including after restriction. This proves the assertion.

In particular, deleting a few troublesome pairs cannot restore the paper’s rule. Any selection retaining the original batch assignments and satisfying the projection test has at most $E+n^2/L=o(n^2)$ pairs. The same bound holds for pairs on which two batchings agree under any one-to-one relabeling on the same coordinates.

## The number of nonempty batches also changes

Restrict now to $0<\delta\le1/2$. This includes the [parameters used for Theorem 1.1][choice] and the schoolbook example. Let $B_H$ count nonempty batches for any paper coloring and $B_F$ for the first-fit procedure. For two batchings at the same grid size,

$$
B_H/B_F = \Omega\left((11/10)^m/(q^2m+1)\right).
$$

Since q is fixed and m grows like $\log_q n$, this gives a polynomial separation. The counts remain separated if one convention pads an exact power of q by one more digit, since that changes the estimates by constant factors.

To see it, extend the [earlier sum-of-squares argument](../../v1-audit/183/README.md#a-concrete-failure-of-reuse-at-94) to arbitrary restrictions. Set $T=\sum_j c_j^2=(2q^3+q)/3$ and $\lambda=q^3/T$. For a fixed suffix sum s the projection test bounds each paper batch size by $C_s$ and the total of such sizes by $q^{2d}C_s$. Hence the sum of the squared batch sizes is at most $q^{2d}T^{m-d}$. There are $\Omega(N^2)$ dropped pairs. Cauchy–Schwarz gives

$$
B_H=\Omega\left(N^4/(q^{2d}T^{m-d})\right)
=\Omega\left(N(q^\kappa\lambda^{1-\kappa})^m\right).
$$

Counting possible sums, distances and first-fit colors gives

$$
B_F\le N(q^2m+1)\left((2-1/q)(61/36)3^\kappa\right)^m.
$$

Here $q^\kappa\ge4$, $\lambda\ge4/3$ and $\kappa\le1/4$. The fourth power of the ratio of the exponential bases is at least $(72/61)^4(4/3)^3/3>(11/10)^4$.

This does **not** prove a runtime improvement. The [formal cost argument][cost] budgets the entire label type, including empty labels. Both procedures still obey the bounds needed for [Theorems 1.1 and 1.2][statements].

### Extending the batch-count separation to every parameter

One can also obtain $B_H/B_F=\Omega((1001/1000)^m/(q^2m+1))$ for **every** fixed $0<\delta<1$. The following refinement erases more coordinates while allowing a bounded number of endpoints per suffix.

Put $\alpha=(1+2/q)\kappa$ and $d'=\lfloor\alpha m\rfloor$. For two independent uniform grid points, the sum j at one coordinate has probability $c_j/q^2$. The mean of $1-1/c_j$ is therefore $(1-1/q)^2$. Since $(1+2/q)(1-1/q)^2<1$, fix a rational $e>0$ with $\alpha(1-1/q)^2<\kappa-e$. Discard pairs for which

$$
\sum_{i\le d'}(1-1/c_{u_i+v_i})>(\kappa-e)m
$$

using coordinates numbered from one. The sum has variance at most m by independence. The threshold exceeds its mean by a fixed positive multiple of m. Chebyshev’s inequality discards only $O(N^2/m)$ pairs, so even after restriction and removal of the kept pairs there remain $\Omega(N^2)$ pairs.

Fix a paper batch and a suffix of u. If t first endpoints remain there, the sum of Hamming distances over ordered pairs of these endpoints is at least $t(t-1)\kappa m$. All these differences lie in the erased coordinates. At coordinate i there are at most $c_{u_i+v_i}$ possible symbols because the sum is fixed. Cauchy–Schwarz on their frequencies bounds the contribution by $t^2(1-1/c_{u_i+v_i})$. Consequently $t(t-1)\kappa m\le t^2(\kappa-e)m$, giving $t\le\kappa/e$.

Each batch with suffix sum s consequently has at most $\lceil\kappa/e\rceil C_s$ remaining pairs. Split it into at most $\lceil\kappa/e\rceil$ groups of size at most $C_s$ and apply the same sum-of-squares argument. This changes only the constant. The new lower bound has exponential base $q^\alpha\lambda^{1-\alpha}$ in place of $q^\kappa\lambda^{1-\kappa}$.

To check that the new base beats the first-fit upper base by more than $1001/1000$, use $q\ge17$ and split into two ranges.

* For $17\le q\le63$ the ratio is increasing in $\kappa$ because $(q/\lambda)^{1+2/q}>3$. The [integer test](test.py) substitutes the largest $u/v$ with $1\le u\le v\le100$ and $q^u\le4^v$. This is a lower bound on $\kappa$. It verifies each strict inequality by raising to the power $qv$.
* For $q\ge64$, $(q-1)^\kappa<4$ and $63^7>4^{20}$ imply $\kappa<7/20$. Use $q^\alpha\lambda^{1-\alpha}\ge q^\kappa\lambda^{1-\kappa}$, $\lambda\ge149/100$ and $q^\kappa\ge4$. Raising the comparison to the twentieth power reduces it to $4^{20}(149/100)^{13} > ((1001/1000)2(61/36))^{20}3^7$.

## Evidence and reproduction

Run `sh replay.sh` here with elan, Lean 4.34.1 and Python 3.10 or newer. The [runner](replay.sh) checks [21 axiom reports](expected.log) and [exact finite output](test.log).

* [Palette.lean](Palette.lean) bounds the recurrence for integer displacements and proves the exponential rate comparison.
* [Aggregate.lean](Aggregate.lean), [Digits.lean](Digits.lean) and [Normalized.lean](Normalized.lean) check the small-fiber inequality from the two capacity bounds. The digit list has one extra zero-capacity slot. Integer upper weights use one plus the floor of the scaled square root.
* [Energy.lean](Energy.lean) checks the sum of squares, the one-digit identity and the batch lower bound from the projection and total capacities.
* [Distance.lean](Distance.lean) checks the per-coordinate distance bound and the inequality for t after clearing denominators.

These Std proofs verify finite arithmetic and list counts. The interpretation of the source loop, geometry of the keys, and asymptotic conclusions are written arguments. We did not rebuild the upstream clique algorithm.

The [finite check](test.py) uses $\delta=49/50$, $q=17$, $m=4$ and $n=83{,}520$. It colors all 83,521 grid points, removes the last one and checks every pair with coordinate sum $(16,16,16,16)$. Of these, 96 are dropped. In forward order, 88 of the 96 have a second pair in the same batch with the same three-digit suffix. All 9,120 ordered cross terms satisfy the required kept condition. Reverse order gives the same counts. A third order gives seven nonempty batches on that sum, two pairs with a repeated suffix and 1,458 valid cross terms. This example checks the distinction at a concrete size. It supplies no estimate of how soon the asymptotic fraction approaches one.

[near]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L109-L124
[restrict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Computing.lean#L59-L94
[loop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Background/Loops.lean#L39-L82
[while]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/WordRAM/Fast/Loops.lean#L14-L36
[listed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Background/Listed.lean#L148-L168
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/batches.tex#L5-L31
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/counting.tex#L9-L29
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L23-L42
[kept]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L186-L199
[identity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Algorithm/Identity.lean#L32-L43
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Algorithm/Cost.lean#L95-L105
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Statements.lean#L10-L27
