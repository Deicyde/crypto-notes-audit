# Note 205 · What does “better than guessing” buy?

**Theorems 1.3 and 1.4 survive.** Over an infinite field any positive uniform success probability in Theorem 1.4 can be replaced by an explicit one, using finitely many nonadaptive linear rules. With three queries and $1\le r=\lfloor\rho n\rfloor\le n-3$, the best guarantee valid for every such code is exactly

$$
\frac{1}{1+\binom{r+2}{3}}.
$$

It can be that small even at fixed error fraction $1/12$ and unbounded dimension. Over a finite field the geometric condition behind this result can hold while **no corrector beats guessing**, even if it reads the whole word. The source's two dimension proofs still go through from the geometric condition alone, with their original constants.

This checks the [linear theorems][paper] and their [formal versions][statements], as [exported][main]. It does not change the [nonlinear reliability check](../../v1-audit/205/Radius.md) or the [empty-code review](../../v1-audit/205/Note205.md). Linear codes contain the zero word. A positive length gives at least one target, so testing that clean word forces $1-\varepsilon\le1$. The strict guessing inequality forces $1-\varepsilon>0$. Thus Lean need not separately assume $0\le\varepsilon<1$ here.

## The exact condition at the original query budget

Let $C\le F^n$, $n\ge1$, $q\ge1$, $0<\rho\le1$. Each requested symbol is a **codeword position** $i$. Say the code passes the erasure test if for every $i$ and every set $E$ of at most $r$ positions there are $S$ disjoint from $E$, with $|S|\le q$, and coefficients such that

$$
x_i=\sum_{j\in S} a_j x_j \quad\text{for all }x\in C .
$$

The corrector does not know $E$. A zero coordinate may use the empty sum. For other coordinates, retaining the direct query $\{i\}$ is essential to the sharp count. A [local decoder](../../v1-audit/206/Sharp.md) for a message coordinate does not in general have this option.

1. **Necessity over every field.** [Definition 1.1][def] requires success for every nearby word. The [arbitrary-coin predicate][pred] counts distinct reads only on those words. [Trimming and averaging][coins] give a bounded tree against any finite input distribution, with error increased by an arbitrarily small amount. The strict guessing inequality leaves room for that increase. The [hidden-coordinate argument of Lemma 6.1][hidden] works for each forbidden $E$, before any maximal family is chosen. If no formula avoids $E$, every potential queried set $S$ outside $E$ of size at most $q$ has a codeword zero there and one at $i$. Independently weight these codewords with uniform scalars from a finite set of size $m$ with $1/m$ below the retained success. Set the entries in $E$ of their sum to zero. Varying the scalar for the set actually read outside $E$ preserves the entire transcript while giving $m$ different target values. This contradicts the average guarantee. The argument includes adaptive trees.
2. **Sufficiency with an explicit probability.** Suppose $0<r<n$, and set $d=\min(q,n-r)$. Fix $i$. For every set $Z$ with $|Z|\le r-1$, enlarge $Z\cup\{i\}$ to $r$ erasures. A formula avoiding these erasures uses at most $d$ positions. Minimize a family of such supports that still avoids every $Z$, keeping one formula per support. For each remaining support $S_j$, there is a witness $Z_j$ of size at most $r-1$ hitting every other support and missing $S_j$. The set-pairs inequality bounds the number of supports by $\binom{d+r-1}{d}$. Add the direct target read and choose uniformly. If $i$ is clean, the direct read succeeds. If $i$ is corrupted, the other errors constitute a permissible $Z$. At least one rule therefore works for every corruption.
3. **Boundary cases.** At $r=0$ one read suffices. At $r=n$ the test forces the zero code, which can be corrected without any reads. Put $D=1$ in those cases and $D=1+\binom{d+r-1}{d}$ otherwise.

[Pairs.lean](Pairs.lean) proves the full set-pairs inequality by a finite double count. Give a disjoint pair of sizes $a,b$ weight $1/\binom{a+b}{a}$. Delete one ground element, discarding pairs whose second set contains it. The cross intersections of the remaining pairs survive. Averaging over deletions preserves each pair's weight, since $a$ times the weight at $(a-1,b)$ is $(a+b)$ times the weight at $(a,b)$. If a first set is empty there is at most one pair. Induction gives total weight at most one.

Thus over an infinite field these three conditions are equivalent at the **same** $q,\rho$.

* Some arbitrary-coin corrector has uniform success greater than zero.
* The erasure test holds.
* A finite-law corrector succeeds with probability at least $1/D$.

The comparison quantifies over the error parameter. It does not assert that a particular larger probability can always be preserved. The same characterization holds for the source's [finite-prior predicate][average] after quantifying over positive uniform success. A finite law gives that property by fixing good coins. The necessity argument starts with precisely this weaker hypothesis.

## Sharpness for every infinite field

For $0<r<n$, choose $r+d$ distinct nodes in $F$, including zero. Choose the others so that all products of distinct nonzero nodes indexed by different subsets are different. Inductively exclude zero and the finitely many ratios of previous subset products. This works in every infinite field, including in positive characteristic.

Evaluate polynomials of degree less than $d$ at those nodes and append $n-r-d$ zeros. Every target passes the erasure test. After $r$ erasures at least $d$ evaluation nodes remain for interpolation. Now receive the values of $X^d$ and the zero padding. For each $d$-subset $S$ of the nodes, the polynomial

$$
f_S(X)=X^d-\prod_{u\in S}(X-u)
$$

gives a codeword at distance exactly $r$. At the zero node, every subset containing zero gives the same value zero. The other subsets give $\binom{r+d-1}{d}$ distinct nonzero values. This is where the [decoder count](../../v1-audit/206/Sharp.md) changes for correction. There are exactly $D$ answers among these witnesses. Even on seeing the whole received word, a corrector has disjoint success events for the $D$ different answers. Its worst-case success is at most $1/D$. [Ceiling.lean](Ceiling.lean) proves this implication for the actual arbitrary-coin predicate, using a uniform prior on one witness per answer.

**At growing dimension and fixed fraction.** Take $k\ge2$, $8r=(2k)^{2k}$, $n=12r$, $q=3$ and $\rho=1/12$. Use the block of $r+3$ evaluations, a separate [Theorem 1.5 grid][grid] of length $8r$ and dimension $k$, then $3r-3$ zeros. The grid's [corrector][gridlean] has success at least $1-6/8=1/4$ even when all $r$ errors land there. This exceeds $1/D$. The common-word witnesses extend by zero. Overall dimension is $k+3=\Omega(\log n/\log\log n)$, and the best uniform success is still $1/D$. For example $k=2$ gives length 384 and success $1/5985$.

## Finite fields and the dimension budgets

Over a finite field of order $h$, the probability $1/D$ beats guessing when $D<h$. Equality need not suffice. Take all quadratics of degree at most two on $F_5$, length five with three queries and $\rho=2/5$. Interpolation on the three survivors passes the test for every pair of erasures. Here $D=5$. On the received table of $X^3$, all five values at zero occur among quadratics at distance two. In descending powers the five coefficient triples are $(3,3,0),(1,4,1),(3,1,2),(2,1,3),(4,4,4)$. Consequently even unrestricted queries cannot beat $1/5$. This code does **not** meet the strict premise in Theorem 1.3 or 1.4.

Why do the numerical bounds still apply? From the erasure test alone a maximal disjoint family of formulas for any nonzero coordinate has union of size greater than $r$, hence strictly greater than $\rho n$. Otherwise a formula avoiding the union would enlarge it. This supplies [Lemma 6.1][pack] with the strict inequality intact. [Corollary 6.3][normal] keeps $m=\lceil\rho n/3\rceil$ formulas, drops zero coefficients and pads with at most two fresh zero columns per formula. The resulting list has $n\le N\le3n$, spans the original dimension and has $m\ge(\rho/5)N$ disjoint triples per nonzero column.

[Budget.lean](Budget.lean) checks the transfer from there, taking the two source rank estimates as explicit hypotheses. With [Theorem 6.8][rank6] it gives the [finite-field budget][finite] $1000 h\rho^{-1}\log_2^2 n$ for $n\ge2$. With [Theorem 11.1][rank11] it gives the [field-independent budget][any] $321600\rho^{-1}\log_2^3 n\log_2\log_2 n$ for $n\ge4$. Neither transfer uses a success parameter after the erasure test. In particular the coefficient in the field-independent bound stays fixed as the success in the growing example tends to zero.

## Reproduction and scope

With Lean 4.34.1, Python 3.10 or later and absolute paths to the two checkouts, run

~~~sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build Shared.Probability.Uniform Shared.Probability.Measure.Definitions \
  Shared.Algebra.Codes.Defs Shared.LinearAlgebra.Subspaces \
  Shared.Cryptography.Definitions.Queries Shared.LinearAlgebra.Logb
lake env sh "$AUDIT/audit-dec27/revisit205/replay.sh" "$SOURCE" > fresh.log
diff -u "$AUDIT/audit-dec27/revisit205/verified.log" fresh.log
~~~

The [runner](replay.sh) uses [pinned source excerpts](extract.py) to assemble one Lean file in a fresh directory. It replaces the local module imports with their contents. It includes the original predicate definitions, hidden-coordinate proof, arbitrary-coin conversions and padding lemmas. [Correct.lean](Correct.lean) proves the characterization and constructs the finite law using the source's query trees. The final two budget checks in that file take the published main bounds as premises. The separate [transfer](Budget.lean) replaces those premises with the earlier rank bounds. No full rebuild of those rank proofs is claimed.

The general polynomial construction, grid composition and sharpness application are written arguments. [check.py](check.py) verifies 144 rational parameter instances, all 113,125 promised target and word pairs for the five-symbol example and six grid parameter choices. It also checks the menu and packing arguments on binary generator matrices with three rows and up to six columns, including repeated columns and zero coordinates. The grid tests check arithmetic only. Compare [finite results](check.log), [22 Lean reports](expected.log) and the [fresh replay](verified.log).

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/intro.tex#L28-L38
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/intro.tex#L13-L15
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/intro.tex#L42-L44
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Statements.lean#L29-L41
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Main.lean#L29-L36
[pred]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Definitions.lean#L29-L51
[coins]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Coins.lean#L23-L93
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Linear/RecoverySets.lean#L22-L35
[hidden]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Linear/RecoverySets.lean#L46-L124
[pack]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Linear/RecoverySets.lean#L128-L151
[normal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Linear/NormalForm.lean#L78-L99
[gridlean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Constructions/Grid.lean#L63-L79
[rank6]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Linear/FiniteField.lean#L67-L85
[finite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Linear/FiniteField.lean#L127-L155
[rank11]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/AnyField/Theorem.lean#L39-L61
[any]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/AnyField/Theorem.lean#L65-L85
