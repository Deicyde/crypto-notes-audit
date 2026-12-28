# Note 195 · At what radius can the two graph sequences be distinguished?

**[Corollary 6.2][paper] holds even under a finite comparison.** For $p=2$ and $m=2^k\ge4096$, take level $m+1$ of the congruence chain and level $m$ of the diagonal chain. Their normalized adjacency ranks differ by at least $1/6272$. Their frequencies of every rooted induced ball agree through radius $2m-1$ and differ at radius $2m$. This checks the actual incidence graphs without replacing entries by gadgets. Even the orders can be matched by refining the first chain when $m\ge 2^{17}$.

## Can shifts cancel on the quotient?

For a general matrix, yes. Two distinct group elements could give the same neighbor and cancel modulo two. [Lean waits until the elements separate][eventual]. For the [matrix used here][matrix], each entry starts with at most one group element, either $1$ or a rectangle $\gamma_{ab}$. [Taking prime-field coordinates][basis] replaces a scalar by its multiplication matrix, leaving that shift unchanged. No cancellation is possible at **any** level.

Use the [paper's notation][group] with $h=p^3$, $q=p^6$, $d=2h$. Write $A=q^2$, $B=2q(d+1)$ and $D=[H:N]$. The rectangular matrix in prime coordinates has $6AD$ rows, $6BD$ columns and [nullity][scale] $6D\nu(N)$. Its symmetric bipartite adjacency matrix has twice the rectangular rank, since the two output blocks are independent. Thus the normalized rank is

$$
R(N)=\frac{2(B-\nu(N))}{A+B}.
$$

For $p=2$ all supported coefficients are one. For other primes use the [integer edge labels][weight] of the statement on local convergence. The two graph statements have [different quantifiers][statements]. The alternating sequence in the second one keeps the same labels on corresponding edges and has distinct subsequential rank limits, as in [the formal proof][main].

## All induced balls through radius $2m-1$

Use a sheet $t\in H$ upstairs. Give each equation at $(a,b)$ the group coordinate $t u_1(a)u_2(b)$, suppressing the basis coordinate. A column unknown has coordinate $t u_1(a)$. The incident row unknown on sheet $t\gamma_{ab}$ has coordinate $t\gamma_{ab}u_2(b)=t u_1(a)u_2(b)u_1(-a)$. Hence each equation–unknown–equation step multiplies on the right by one horizontal or one vertical increment, possibly zero.

For any normal $N$ in $G$ contained in $N_m$, projection onto the finite graph is onto each rooted ball, by lifting walks. A collision in a ball of radius $r$ gives a closed walk downstairs of length at most $2r$ that fails to close upstairs. An extra induced edge gives the same obstruction. The two paths to its endpoints have opposite parity, so their lengths plus one are still at most $2r$. Returning to the same vertex type makes the product of increments a nonidentity element of $N$, up to conjugacy. One may cyclically start at an equation. There are at most $r$ increments.

Cyclic reduction leaves an alternating word of even length $\ell\le r$. A single surviving letter is impossible because $N_m\subseteq H$ has zero position. In the [polynomial representation][group], the trace of an even alternating product has degree exactly $\ell$. Its top term is a nonzero scalar times the trace of one diagonal matrix unit. But a determinant-one matrix $P$ congruent to the identity modulo $z^m$ satisfies

$$
z^{2m}\mid\det(P-I)=2-\operatorname{tr}P.
$$

Therefore $\ell\ge2m$. This excludes both failures through radius $2m-1$. Each type has the same share of roots on every quotient, so [all the requested frequencies][balls] agree, including labels, without any interchange of limits.

## A first failure at exactly $2m$

Take $m=p^k$ with $k\ge1$. Compare $S=N_m\cap K_m$ with $N_{m+1}$. These are terms of [the two actual chains][chains]. Use the degree-zero unknowns, which keep the basis coordinate fixed. Starting at $(0,0)$, take $m$ repetitions of a unit horizontal step and a unit vertical step. This uses $4m$ edges. The coordinates return, and the group displacement is $P^m$ for $P=u_1(1)u_2(1)=I+zW$. In characteristic $p$,

$$
P^m-I=z^mW^m.
$$

Here $W(0)$ swaps the two coordinates, hence is invertible. The displacement belongs to $N_m$ and misses $N_{m+1}$. It also belongs to $K_m$ because replacing the steps by their field traces still gives a matrix equal to $I$ modulo $z$ before the power.

The two halves of this closed walk in the $S$ graph, taken from opposite ends, identify two distinct vertices of the infinite ball of radius $2m$. Every projected ball has at most its original size, and this type has strictly less. At $N_{m+1}$ every ball of that radius still has its original size. Thus even the **mean number of vertices in a rooted ball** distinguishes the graphs at this radius. No knowledge of the types is needed by the observer.

In fact each equation root loses at least $(q-1)^2$ vertices. Repeat the walk for every pair of nonzero increments. The same power argument closes it modulo both tests defining $S$, also after conjugating for the starting position. The two half-walks have distinct alternating words of length $m$, one starting horizontally, the other vertically. Since $m\ge2$, each word records both increments. Thus the pairs being identified are disjoint in the infinite ball.

## A numerical separation independent of the radius

For $p=2$, $A+B=6272$. The trace map on the field is onto. The [image defining $G/K_m$][few] is generated by two involutions whose product $P$ has order exactly $m$ modulo $z^m$, by the same power calculation at $m$ and $m/2$. The first involution is outside the cyclic subgroup, as seen modulo $z^2$ from the two position coordinates. Thus $[G:K_m]=2m$. Applying [Propositions 4.1 and 5.1][bounds] gives

$$
\nu(S)\le2048/m,\qquad \nu(N_{m+1})\ge1,\qquad
R(S)-R(N_{m+1})\ge\frac{2(1-2048/m)}{6272}.
$$

One could still guess the chain from the total graph order. To control that objection take $m\ge2^{17}$. Lifting solutions from $N_m$ to $S$ preserves their independence, so $[N_m:S]\ge m/2048\ge64$. Yet $[N_m:N_{m+1}]\le64$. Indeed diagonal entries have only even powers and off-diagonal entries only odd powers. At even degree $m$ only two diagonal coefficients remain and determinant one fixes their sum.

Refine the congruence chain through every power-of-two index, keeping normality in $G$. Between consecutive levels work modulo the smaller subgroup. Each nontrivial normal subgroup of a finite 2-group meets the center nontrivially by counting conjugation orbits, so one can remove a central subgroup of order two and repeat. Indices grow without bound because $H$ is infinite and the chain residual. The refined term $T$ with $[H:T]=[H:S]$ lies in $N_{m+1}$ and contains a deeper congruence term. [Monotonicity][mono] gives $\nu(T)\ge1$. The exact first radius and rank separation therefore still hold for equal orders.

This radius grows at least logarithmically in the common order $n$. Modulo $z^m$, three entries determine the fourth by determinant one, since the first diagonal entry is a unit. For elements of $H$ each of those three entries has at most $m/2-1$ free coefficients by parity and reduction modulo $z^2$. Hence $n\le37632\cdot2m\cdot64^{3(m/2-1)}\le2^{10m}$ in this range.

## Checks and limits

[Radius.lean](Radius.lean) checks the degree and determinant of every nonempty alternating product starting horizontally, the resulting length bound for even products and the prime-power identity with its first nonzero coefficient. The recurrence multiplies by the matrix with rows $(xz,1)$ and $(1,0)$. Two consecutive such factors give the required horizontal and vertical steps. See [the Lean log](Radius.log). The walk, group and index arguments are written proofs. We use the paper's solution bounds and did not rebuild Lean upstream.

[The exact replay](graph.py) constructs the actual one-sheet binary matrix in a polynomial basis. It checks connectivity and computes rank 11,322 by elimination on 24,576 equations and 13,056 unknowns, giving adjacency rank 22,644. At $m=2$ the two groups of sheets are trivial and additive $\mathbb F_{64}$, since the first coefficient of a rectangle at degree two is $a^8b$ on both diagonal entries and takes all 64 values. A breadth-first search from the origin equation in the first basis coordinate gives ball sizes 1, 3, 129, 445 on both graphs, then **5,044 and 9,013**. The difference is exactly $63^2$.

The replay also squares the polynomial matrix without truncation through $m=2^{20}$ and separately checks the cycle lengths in the degree-zero unit grid. The large quotient graphs are not enumerated. See [the log](graph.log).

With Lean 4.34.1 and Mathlib on LEAN_PATH, run

~~~sh
lean -j1 -DautoImplicit=false Radius.lean
python3 -B graph.py | diff -u graph.log -
~~~

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/consequences.tex#L13-L23
[eventual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Graphs.lean#L65-L79
[matrix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Construction.lean#L111-L122
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Nullity/Scalars.lean#L50-L54
[group]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L19
[scale]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Nullity/Scalars.lean#L67-L84
[weight]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Graphs/Weighted.lean#L85-L104
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L51-L61
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Main.lean#L44-L83
[balls]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Graphs/Periodic.lean#L78-L97
[chains]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L118-L125
[few]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L47-L56
[bounds]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L104-L112
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L37-L45
