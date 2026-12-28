# Note 141 · Can the same stable family be carried up to the formal threshold?

**No. At the exact level in Theorem 5.2, a stable family can fail to extend even one level with its old sets unchanged.** This is true even with a binary constraint, all three values present at each variable and all local sets closed under the Taylor operation. It rules out a shortcut for [finding 37](../../levels-and-shifts/Levels.md). The audit’s separate induction proves the printed implication directly. The main result needs only the larger upstream bound.

## Check the actual size of the gap

For $d=3$ and $r=\ell=2$, an idempotent [binary Taylor operation][taylor] is exactly a commutative idempotent operation. On two or more values, an identity identifying a diagonal term with a mixed term forces a projection, which fails the Taylor test in its selected coordinate. The two diagonal terms cannot agree identically. This leaves the swap identity, sufficient in both coordinates. On one value the claim is immediate.

Each unordered pair of distinct elements can have any output. There are $1,2,27$ tables on fixed sets of sizes $1,2,3$. Thus [the paper][paper] counts $M=3+3\cdot2+27=36$. Independently, count isomorphism classes by averaging fixed counts over permutations. On three values the identity fixes 27 tables and every other permutation fixes three. A transposition forces one pair’s output and leaves one free orbit of pairs. A three-cycle gives one orbit with any initial output. There are seven classes at size three and one each at sizes one and two. As [explained in the earlier argument](../../levels-and-shifts/Levels.md#why-the-induction-still-works), two eligible operation tables have equal profiles exactly when they are isomorphic. The extra unit in the strict height bound accounts for the singleton class.

With the [common constants][constants] $K=r(2^d r)^{dr}=33{,}554{,}432$ and $N=\max(\ell^d,3d)=9$, the paper gives $k=K+36N=33{,}554{,}756$. The [upstream count][larger] $2^d d^{d^\ell}=157{,}464$ gives $34{,}971{,}608$, a gap of **1,416,852**. The [revised count](../../levels-and-shifts/Levels.lean#L11-L28) gives $K+9N=33{,}554{,}513$.

## A witness at the paper’s level

The example works for every $k\ge2$. Use variables $a,b,c$ and a set $P$ of $k-2$ further variables, all with values in $\{0,1,2\}$ and operation maximum. The only constraint is $a=2\iff b=2$. It is closed under maximum.

Let $S$ be the solutions satisfying these **additional rules for selecting rows**. When every variable in $P$ is zero, require

$$
a=0\ \Longrightarrow\ c=0,\qquad b=0\ \Longrightarrow\ c=1.
$$

Use the projections of $S$ on every proper subset of the variables. On $P\cup\{a,b\}$ also include the all-zero tuple $z$. Every strict restriction of $z$ already occurs. Make one missing coordinate 1, and choose $c$ to satisfy the remaining implication, if any. The local sets are closed under maximum because a zero in a maximum requires two zeros, and the added tuple is the least element. They project onto every domain. All are partial solutions of the one actual constraint.

Every tuple except $z$ has a one-row witness from $S$. For $z$, set all of $P$ to zero and use this signed table, in order $a,b,c$.

$$
[000]-[100]+[101].
$$

Its total is one. Reduce modulo any prime $p$ by using $p-1$ copies of the middle row, as allowed by [Lean's table definition][table].

* Omit $c$. The last two rows cancel, leaving precisely $z$.
* Omit $a$. The first two rows cancel, leaving the restriction of $101\in S$.
* Omit $b$. Each row can be completed by setting $b=1$.
* Omit any coordinate of $P$. Setting it to 1 disables both extra rules.

Every proper subset is covered. The resulting marginals therefore meet the [stability requirement][stable] for both primes 2 and 3. In Lean take the full assignments representing each allowed restriction and the empty set on the full scope.

At level $k+1$, [consistency][consistent] would extend $z$ to a full row. Its restriction omitting $b$ forces $c=0$, while its restriction omitting $a$ forces $c=1$. Even the **existence of that row** is impossible. The instance itself has many solutions. Indeed all three completions of $z$ solve the actual constraint. The obstruction concerns the supplied family, which need not be the largest family left by the algorithm.

## Why the repair still works

The [source statement][original] uses the larger count. The [audit theorem](../../levels-and-shifts/Paper.lean#L39-L46) uses the paper’s count for all $d,r,\ell\ge2$ under the same Taylor and size conditions. Those are precisely the [standing assumptions][arity], including [the lower bound on $d$][domains]. Ordering each labelled subset identifies its operations with the canonical tables of that size. The [count comparison](../../levels-and-shifts/Paper.lean#L9-L37) pays for a strict height bound using one singleton. The [strict decrease](../../levels-and-shifts/Levels.lean#L42-L65) discards the profile of a largest nontrivial domain. The induction thus needs fewer levels and only [lowers][lower] its input family.

For general paper inputs the passage to the [Lean representation][representation] uses the [table lemma][lemma] separately for each fixing witness and prime. Give each global row its coefficient in copies modulo the prime. Every variable has a nonempty domain, so each local tuple has full representatives. Restriction closure follows from the prime 2 test and no condition is imposed beyond the level when higher sets are empty. This correspondence is a mathematical argument, outside the checked induction.

[Theorem 1.2][main] already follows by using arity four and the bound in Remark 5.3. The general threshold discrepancy and this explicit failure of extension leave that implication intact.

## Reproduction

Run **lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Family.lean** and compare the [axiom report](Family.log). The [standalone proof](Family.lean) checks the binary constraint on all represented pairs, the three cases of cancellation or support for any proper scope, the choice of witness for each tuple and the impossibility of extending the zero tuple. It permits any type of padding coordinates. The translation from these cases into modular tables, the cardinality argument and the correspondence with the upstream definitions are by hand.

Run **python3 -B family.py** and compare [the transcript](small.log). The [check](family.py) counts fixed tables by orbits and exhausts all scopes, rows, projected sets, pairs for closure under maximum and both modular witnesses for $k=2,3,4,5$. The argument above handles the printed level. We also reproduced the earlier [finite checks](../../levels-and-shifts/tests.log) and inspected the [induction replay](../../levels-and-shifts/induction.py#L48-L70) and [its two theorem signatures and axiom lists](../../levels-and-shifts/induction.log). No fresh build of that induction or the full upstream project was run in this review.

[taylor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L48-L54
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/induction.tex#L23-L31
[constants]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Algebras.lean#L191-L196
[larger]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Induction/ListOfAlgebras.lean#L51-L64
[table]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Tables.lean#L29-L46
[stable]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/stable.tex#L29-L38
[consistent]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/StableFamilies.lean#L38-L44
[original]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Induction.lean#L147-L155
[arity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/induction.tex#L3-L16
[domains]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/stable.tex#L5-L8
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Multisorted.lean#L35-L48
[representation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/StableFamilies.lean#L17-L34
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/stable.tex#L11-L27
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Main.lean#L25-L58
