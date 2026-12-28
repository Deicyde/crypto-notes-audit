# Note 194 · How much of Wall’s condition can finite tests see?

**Theorem 1.1 passes this recheck.** The [paper][intro] requires vanishing third cohomology for *every* local coefficient module. The [Lean definition][wall] quantifies over all additive groups with a deck action, including infinite ones. It also requires existence of a universal cover and vanishing integral homology there above degree two. The [main statement][statements] and [proof][end] use this full condition. The [shape of the group][shape] supplies the virtual freeness used below.

For this fundamental group, **finite modules alone would suffice**, provided there is no bound on their size. One can even use just ordinary homology over prime fields on finite regular covers. This works because the group is virtually free and the complex is finite of dimension at most three. It gives an independent check on the scope of both Theorem 1.1 and [the cover formulation][looks] of Lemma 4.1.

The [earlier tests](../../v1-audit/194/Covers.md) showed why a fixed cutoff is dangerous. Here are exact minima for two changes to the attaching sphere. Both keep the twelve cells, the fundamental group, ordinary integral homology, the universal-cover homology condition and the obstruction to a two-dimensional model. Only the all-coefficients clause of Wall’s condition fails.

| Attaching cycle | Least size of a detecting module | Fewest sheets, connected cover | Fewest sheets, connected regular cover |
|---|---:|---:|---:|
| Original $\sigma$ | No failure | No failure | No failure |
| $f_r(t)\sigma$, $r=q-1$, prime power $q\ge3$ | $q$ | $q-1$ | $q-1$ |
| $(1+m-ma)\sigma$, $2m+1=p$ an odd prime | $p^3$ | 8 | 5,616 |

Here a module detects nonzero $H^3$, and a cover detects nonzero $H_3$ over some prime field. For the last row **only characteristic $p$ works**, and the smallest nonzero third cohomology group among finite modules has order $p^2$. For instance at $p=3$ the minima are 27 elements in the module and 9 in cohomology. The regular-cover minimum uses the [small simple group classification](Regular.md). The changed spaces are tests of the theorem’s hypotheses. Neither is the witness constructed in the paper.

## Why finite coefficients and finite covers suffice

Let $X$ be a finite connected CW complex of dimension at most three with virtually free fundamental group $\pi$. All of the following conditions are equivalent.

1. $X$ satisfies Wall’s D(2).
2. $H^3(X;M)=0$ for every finite additive group with a $\pi$-action by automorphisms.
3. $H_3(X_J;\mathbb F_p)=0$ for every prime $p$ and every connected finite cover, corresponding to $J\le\pi$ of finite index.
4. The test in 3 holds on the connected finite **regular** covers.

Write $R=\mathbb Z[\pi]$. Choose a universal cover and use cellular chains as left $R$-modules. All universal covers are isomorphic over $X$, with the coefficient actions transported by conjugation. The [singular cochains in Lean][wall] compute local coefficient cohomology. To pass to cellular cochains, filter by the lifted skeleta. The relative cohomology of consecutive skeleta is concentrated in the cell degree, by excision on the cells with the coefficient system trivial on each disk. Choosing a lift of each downstairs cell gives one copy of $M$ per cell there. The connecting maps use the corresponding lifted incidence numbers and deck translations. Thus the cellular coboundary is precomposition with the lifted cellular boundary. This comparison accounts for the singular cocycle condition in degree four even though there are no four-cells.

Write $d:C_3\to C_2$ for the last boundary. Vanishing in degree three means every map $C_3\to M$ extends along $d$. For $M=R$ extend the coordinate functionals of a free basis of $C_3$ and assemble a left inverse to $d$. Conversely, a left inverse gives every extension and makes $d$ injective, which proves the remaining homology clause. [Top.lean](Top.lean) checks this argument and preservation of the extension property under products and quotients for projective $C_3$.

Set $N=H^3(X;R)$, a finitely presented **right** $R$-module, the cokernel of the map between the duals of $C_2$ and $C_3$. Finite freeness and right exactness give

$$
H^3(X;M)\cong N\otimes_R M,\qquad
H^3(X_J;\mathbb F_p)\cong N\otimes_R\mathbb F_p[\pi/J]
\cong (N/pN)_J .
$$

For the middle identification, evaluate an equivariant cochain with values in functions on $\pi/J$ at the identity coset. Its inverse sends a $J$-invariant cochain $c$ to the function with value $c(g^{-1}x)$ at $gJ$ on input $x$. The coset set is finite, so functions and the permutation module agree. The last quotient imposes the relations $nj=n$ for $j\in J$. Over a field ordinary third cohomology is dual to third homology.

Now 1 implies 2, the finite permutation modules give 2 implies 3, and 3 implies 4. If 1 fails then $N\ne0$ by the coordinate test. The argument below gives a prime and a finite-index normal $J$ for which the last quotient is nonzero, contradicting 4. Any family of normal subgroups cofinal among finite-index subgroups works too, since shrinking $J$ only removes relations.

### Why a nonzero finitely presented module survives

Turn right actions into left actions by inversion. Restrict to a finite-index free subgroup $H\le\pi$. A finite presentation remains finite, since $R$ is finite free over $\mathbb Z[H]$. The group $H$ is finitely generated by finite index and finiteness of the one-skeleton.

* If every element of $N$ has finite additive order, take a common multiple of the orders of finitely many module generators. This kills $N$. For the least positive annihilator $d>1$ and a prime $p\mid d$, equality $N=pN$ would make $d/p$ another annihilator.
* Otherwise $N\otimes_{\mathbb Z}\mathbb Q$ is a nonzero finitely presented $\mathbb Q[H]$-module. By the [finite-dimensional representation argument](Compress.md), map it to a finite-dimensional rational representation keeping some generator $x$ nonzero. Compose with a linear functional taking its image to 1. The values on $N$ belong to the subring of $\mathbb Q$ generated by finitely many entries of the generator images, the functional and the matrices of free generators **and their inverses**. No prime larger than all those denominators can appear in a reduced denominator in the subring. Thus $x\notin pN$ for every such prime. [Primes.lean](Primes.lean) checks the bounded-exponent argument, the denominator arithmetic and the resulting existence of arbitrarily large witnessing primes in this second case.

In either case $N/pN$ is nonzero and finitely presented over $\mathbb F_p[H]$ by reduction of the presentation. [Compress.lean](Compress.lean) gives a map to a finite-dimensional representation $W$ preserving any chosen nonzero element. The construction keeps the intermediate vectors along the finitely many words in the relations and extends each partial generator action to an invertible linear map. Freeness lets us use these choices simultaneously.

Choose a functional on $W$ sending the preserved image to 1. Its stabilizer $J$ in $H$ has index at most $|W|-1$, by the orbit of the functional. The composite vanishes on every $jy-y$ for $j\in J$ and still takes value 1. It works also for the normal core of $J$ **in $\pi$**, a finite-index normal subgroup. [Orbit.lean](Orbit.lean) and [Field.lean](Field.lean) prove this step, including $[\pi:J]\le[\pi:H]\cdot(|W|-1)$ before taking the core. We need only some element of the integral module to survive reduction. The stronger statement about any specified nonzero element is used over a field.

### What this says about the paper’s inclusion

For a finite CW pair $(X,L)$ with connected $X$ and virtually free $\pi$, the [formal test][definition] of zero relative homology on every cover is equivalent to testing only finite regular covers over all prime fields. Always use the **full preimage** of $L$. The same equivalence holds if the finite tests use integral homology, by universal coefficients.

Indeed, apply the module argument to the relative cellular complex upstairs. It is bounded and finite free over $R$. Start in its lowest degree with nonzero term $P$. If the incoming differential is not onto, its nonzero cokernel is finitely presented, and reduction followed by coinvariants on some finite regular cover leaves a nonzero cokernel. This is homology in that degree. Otherwise split the surjection onto $P$ by projectivity and remove the resulting contractible two-term summand. The new bottom term is a finitely generated projective direct summand. Its next cokernel is still finitely presented, since the target is finitely presented and the source finitely generated. Iterate, including the last term with zero incoming map. All splittings persist under the cover and field functors.

Consequently the universal relative complex contracts over $R$. The cellular inclusion is degreewise split, so its cone is homotopy equivalent to that relative complex and the inclusion is a chain homotopy equivalence. This descends to arbitrary covers, including disconnected ones by direct sums. The reverse implication also follows by applying coinvariants and reduction to the homotopies. See the [direct inverse for the paper’s pair](../wall194/README.md). This is a relative criterion for the specified inclusion. Vanishing of absolute third cohomology by itself would not identify a particular subcomplex.

## How sharp is the size bound?

For **any** fundamental group and finite connected complex of dimension at most three, suppose $M$ is finite and $H^3(X;M)\ne0$. Fix a prime $p$ dividing the order of this finite cohomology group. Right exactness gives $H^3(X;M/pM)=H^3(X;M)/pH^3(X;M)\ne0$. On $M/pM$, take the orbits of all nonzero vectors. The direct sum of their permutation modules maps onto $M/pM$ by sending each basis vector to its label. Some orbit module has nonzero top cohomology. Its connected cover therefore detects $H_3$ in the **same characteristic**, with degree at most

$$
|M/pM|-1\ \le\ |M|-1.
$$

The bound applies before taking the normal core. A regular cover can require many more sheets.

### Equality for every prime power at least three

In the [actual lifted basis][lemma] the cycle $\sigma$ replaces the fifth two-cell and the last boundary sends $\tau$ to $\sigma$. For any $T\in\mathbb Z[G]$ the cycle $T\sigma$ is realized by a sphere by the same Hurewicz argument. Denote the new space by $X_T$. Only the three-cell changes. Every equivariant cochain can prescribe its value on $\sigma$ freely, so $H^3(X_T;M)=M/TM$ as additive groups. Augmentation one keeps the ordinary cellular chains unchanged. [Theorem 1.3][statements] then still rules out a two-dimensional homotopy model.

Let $q\ge3$ be a prime power, $r=q-1$, and use

$$
P_r(z)=\prod_{j=1}^{r-1}(z^j-1),\qquad f_r(z)=1-P_r(z)^r,\qquad T=f_r(t).
$$

We have $f_r(1)=1$. The universal boundary is injective because $t$ maps to a generator of $\mathbb Z$ with the other four letters sent to zero. Multiplication on the right by the nonzero Laurent polynomial $f_r(t)$ acts separately on each right-multiplication orbit $g\langle t\rangle$, a copy of the integral Laurent polynomial ring.

On any cover of degree less than $r$, every sheet lies on a $t$-cycle of length $j<r$. The corresponding factor kills that basis vector, so $T$ acts as the identity over the integers. On any module of order at most $r$, every nonzero element likewise has orbit length at most $r-1$. [Length.lean](Length.lean) proves both tests. But let $t$ act on the additive group of $\mathbb F_q$ by multiplication by a generator $\xi$ of $\mathbb F_q^\times$, with the other letters acting trivially. Then $P_r(\xi)\ne0$ and $P_r(\xi)^r=1$, so $T$ is zero. The cyclic $r$-sheeted cover also detects the change. Over $\mathbb F_q$ the function $x\mapsto x$ on $\mathbb F_q^\times$ is a shift eigenvector. [Cycle.lean](Cycle.lean) checks both failures. Rank is unchanged by field extension, so the prime field already detects the cover.

More precisely, on an $r$-cycle the determinant over the integers is $(1-r^r)^{\varphi(r)}$. At every nonprimitive $r$th root a factor vanishes. At a primitive root, the product is $(-1)^{r-1}r$ by evaluating $(z^r-1)/(z-1)$ at 1. The same argument over $\mathbb F_q$ gives nullity exactly $\varphi(r)$, since the $r$th roots are distinct there.

### A fixed cover degree with an arbitrarily large coefficient requirement

Use $T=1+m-ma$ where $p=2m+1$ is odd prime. Its augmentation is one and $T(1+m+ma)=p$. Thus the universal boundary remains injective, and the operator is invertible over the rationals and in every other characteristic on every cover. A fixed sheet of $a$ contributes an identity block. A transposed pair contributes

$$
\begin{pmatrix}1+m&-m\\-m&1+m\end{pmatrix}
$$

with determinant $p$ and Smith entries $1,p$. Detection in characteristic $p$ is equivalent to $a$ moving a sheet. The [minimum degrees](Regular.md) are 8 and 5,616. In particular even **all** covers with solvable monodromy miss the change, since $a$ belongs to the [perfect commutator subgroup][shape]. No fixed finite list of primes can certify the test across these examples.

For an arbitrary finite additive coefficient group, the cokernel identifies with the negative eigenspace of $a$ on $M/pM$. The [lower bound](Lower.md) proves there must be at least two negative dimensions and one positive dimension if $a$ acts nontrivially. The [matching representation](Representation.md) realizes both minima for every odd $p$, including 3. [Join.lean](Join.lean) verifies all five relators in the actual quotient presentation and proves that $(p^3,p^2)$ is the coordinatewise least attainable pair of sizes.

## Replay and limitations

From this directory with the [pinned Mathlib build][pin] in `LEAN_PATH`, run `sh replay.sh /path/to/crypto-notes` using Lean 4.34.1 and Python 3. The [runner](replay.sh) checks the source revision, compares the group declarations byte for byte, rejects placeholders and warnings, builds 17 fresh modules and compares all 84 axiom reports with [expected.log](expected.log). [check.py](check.py) independently computes the integer determinants, prime-field ranks and finite group actions recorded in [check.log](check.log). The [fresh replay](verified.log) includes both outputs.

The Lean checks cover the indicated algebra and group arguments. The integral passage between rings, the comparison of singular and cellular cohomology, the covering-space deductions, the classification input and the general determinant formula are written arguments. The finite examples in Python are cross-checks. This replay does not rebuild the upstream topology project.

[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/complex.tex#L7-L23
[looks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Complex.lean#L79-L105
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Complex/LookingFlat.lean#L16-L18
[wall]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Definitions/Topology.lean#L90-L119
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Statements.lean#L17-L35
[end]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Theorems.lean#L17-L51
[pin]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lake-manifest.json#L4-L12
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/intro.tex#L3-L45
[shape]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Statements.lean#L57-L73
