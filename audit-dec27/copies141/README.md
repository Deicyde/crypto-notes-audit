# Note 141 · A rank test can certify solvability without being able to name a solution

**Theorem 1.2 and Corollary 11.2 pass this comparison.** Theorem 1.2 uses the original linear system. Repeated columns enter the proof of Corollary 11.2, where they preserve each solvability answer. Yet on a problem with just **one possible value for each variable**, the repeated system over the two-element field has no solution that is invariant under even one swap of two variable names. The original system has the constant solution 1. This happens at every level $k≥2$, including all sufficiently large levels of the main theorem.

## Which statement is at stake?

The [paper’s main theorem][main] and [Lean’s statement][stmt] choose a single level threshold for given bounds $d,r≥2$ on domain size and arity. The threshold works at **every** higher level for all languages with those bounds and a Taylor polymorphism. The [formal proof][level] uses the stated explicit level. The [rank logic corollary][cor] and [its formal statement][formal] require one sentence per tractable language deciding solvability on every finite instance, including the empty instance. [The final deduction][end] takes a suitable level for the language and applies [definability of acceptance][accept]. Empty and one-variable structures get a separate case. The output of this sentence is a truth value.

The [paper’s proof][cor] uses a copy of an unknown for each ordering of its variables and requires the copies to be equal. To implement that convention, index each equation by orderings too. For a marginal equation on an ordered set $U$ and a new variable $v$, reference the copy with $v$ appended to that same ordering for every extension. Use one copy per term of each ordered equation. Enforce the equalities between different orderings separately. A solution on sets lifts by giving each ordering the same value, and descends by forgetting the order. The copies of the constant solution are still constant.

[Lean instead][test] names a partial assignment with a tuple of variables. There can be many names even for the empty assignment. Each name contributes a separate column with its **own** unknown. [Positive and negative columns][rows] encode a coefficient of minus one using only incidence matrices. The [rank equivalence][repeat] works because the map from names to assignments is onto. Equivalently, to return to the smaller system, add the coordinates of the copies of each signed assignment. In the other direction put the required value in one copy and zero in the rest. This argument works in every characteristic, even when the number of copies is zero modulo the prime.

## What the extra freedom costs

Take a one-element domain, the empty constraint language and an empty list of constraints on any finite variable set $V$ with at least two elements. These are [legal inputs][input]. A constant binary operation is Taylor here. The solution of the constraint problem is unique. Take the first round, target the empty partial assignment, and use the prime 2, which every cutoff $d≥2$ in Theorem 1.2 includes.

1. In the [original equations][equations], put weight 1 at every partial assignment. There is just one extension by any new variable. Conversely, fixing the empty weight to 1 forces the weight on $\{a\}$ to be 1 and then the weight on $\{a,b\}$ to be 1 for distinct $a,b$. This uses two marginal equations. Removing that pair from the allowed family makes the test impossible.
2. For this domain the [decoder][code] reads $k$ pairs of variable names. A pair of unequal entries assigns the unique value to its first entry. Equal entries do nothing. A code for the assignment on exactly $\{a,b\}$ therefore uses both names. If a permutation of order two exchanges $a,b$, applying it to every entry of such a code produces a different code for the same assignment. This holds even if the permutation moves other names too.
3. If a vector of column values were unchanged by that permutation, the positive columns for this assignment would form equal pairs. Their sum over the two-element field would vanish. The same vector would then pass the support equation **forbidding** this assignment. All other equations still hold, so [the reduction back to the original equations][reduce] contradicts step 1. In particular one cannot impose equality of duplicate values on top of Lean’s repeated-column construction. That combination differs from both correct encodings above.

For three variables and $k=2$, the original signed system has 14 columns and the repeated system has 162. Both coefficient matrices and both augmented matrices have rank 14. Requiring invariance under a swap, by identifying columns along its orbits, gives ranks **6 and 7**. The right side is outside the column span. [Exact computations](check.log) also test the limits. At $k=1$ on four variables the swap condition still allows a solution.

## Why the distinction persists with parameters

Give a formula the target code consisting entirely of a third name $c$. It decodes to the empty assignment. A swap of $a,b$ fixes this code and preserves the instance. [Every formula in the formal logic respects such renamings][iso]. If one formula per sign could read out the solution bits from a column code, those bits would be unchanged by the swap. The contradiction holds with **any** additional parameters provided at least two names occur in neither the target code nor the parameters. It concerns the first repeated linear system in `definable_test`, before [the final encoding of the block indices for rank comparison][blocks].

Even a short list of possible solutions cannot repair this uniformly. If $t$ names remain unused, form $\lfloor t/2\rfloor$ disjoint swaps. Acting on one solution by the different products of these swaps produces $2^{\lfloor t/2\rfloor}$ distinct solutions. An equality between two of them would make a nonempty product of disjoint swaps preserve the original solution, contradicting step 3. Thus any nonempty set of solutions closed under the renamings fixing the parameters has at least that size. This counting consequence is a written argument.

[The iteration][rounds] records only which assignments have failed a solvability test. Its remaining family depends on whether any code of an assignment has been deleted. The proof identifies that family at each stage with the one in the original algorithm. No step asks for a vector, an invariant list of vectors or an ordering of the input. This check concerns the representation of an auxiliary linear system. It gives no obstruction to finding the unique solution of the constraint problem itself.

## Which groups of renamings admit a solution?

Here is an exact criterion, as a written extension. Keep the same singleton problem, initial family, empty target and at least two names. Let $G\leq\mathrm{Sym}(V)$ be a group of permutations of the names acting on codes coordinate by coordinate. Use a prime $p$ and $k≥1$. For this test to occur in the algorithm take $d≥p$. A Sylow $p$-subgroup $P$ of $G$ has order the largest power of $p$ dividing $|G|$.

**A $G$-invariant solution exists exactly when either $p$ does not divide $|G|$, or $k<p$ and $P$ fixes at least two names.** The count of fixed names is independent of the choice of Sylow subgroup since they are conjugate.

Every set $T$ of at most $k$ names indexes a unique partial assignment. Summing the positive copies over the codes of that assignment must give 1, by adding one variable at a time from the empty assignment. The opposite equations force the negative sums to be $-1$. Conversely these sums suffice for all the equations. The whole system is invariant under renaming because decoding commutes with permutations and no names are distinguished in the empty target.

* If $p$ divides the group order and $k≥p$, take an element of order $p$ and a cycle of $p$ names it moves. For $T$ equal to this cycle, every code contains all those names. Its orbit under that element therefore has size $p$, making the required positive sum impossible.
* For $k≥1$, if $P$ fixes no name, even the codes of the empty assignment have no fixed point. If it fixes exactly one name, no code for the singleton assigning that name can be fixed, since it needs an unequal entry. In either case all orbit sizes in the indicated fiber are multiples of $p$.
* When $k<p$ and two names are fixed by $P$, choose one $T$ per $P$-orbit of sets. The subgroup of $P$ preserving $T$ fixes $T$ pointwise, since its orbits there have size a power of $p$ smaller than $p$. Make a code using the names in $T$ as owners, pairing each with one of the two fixed names different from it. Fill unused places with equal fixed entries. This code is fixed by that subgroup. Transport the choice around the orbit, consistently giving one code per set. Give it weights $1,-1$ and give the other codes zero. This produces a $P$-invariant solution.
* When $p$ does not divide $|G|$, $P$ is trivial and any solution works for $P$. In either positive case, sum translates of a $P$-invariant solution over representatives of the left cosets of $P$ in $G$, and divide by their number. That number is invertible in the field. The result is $G$-invariant and still solves the inhomogeneous equations.

In particular, at $k≥p$ every solution has stabilizer of order prime to $p$. For the full symmetric group on any $t$ names, keeping the other names fixed, each orbit of solutions has size divisible by $p^{\sum_{j≥1}\lfloor t/p^j\rfloor}$, the full power of $p$ in $t!$. This strengthens the disjoint-swap count above. [A separate enumeration](orbits.py) checks the criterion by [rank computations](orbits.log) for every cyclic permutation type on two to five names, levels 1–3 and primes 2, 3, 5, 7. With a three-cycle and two fixed names modulo three, the invariant solution disappears exactly at level three.

## Reproduction and scope

Use absolute paths and Lean 4.34.1 with Python 3.10 or newer.

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build TractableCSP.RankLogic.Codes TractableCSP.RankLogic.System TractableCSP.RankLogic.Isomorphisms
lake env sh "$AUDIT/audit-dec27/copies141/replay.sh" "$SOURCE"
~~~

[Copies.lean](Copies.lean) imports the source definitions, the original matrix equivalences and formula invariance. It repeats the local row and column maps of `definable_test` for the specified language and target. It checks feasibility, the pair obstruction for every involution exchanging the two names, the tied-copy consequence, and impossibility of a formula selecting the bits. [The runner](replay.sh) compares [16 axiom reports](expected.log) and [the finite rank tests](check.py). The ordered-copy implementation, general prime criterion, orbit count and link to the conclusions are written arguments. This does not rebuild the full tractability theorem.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L58-L62
[stmt]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Statements.lean#L17-L35
[level]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Main.lean#L46-L60
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/corollaries.tex#L13-L19
[end]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Main.lean#L93-L98
[accept]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/RankLogic.lean#L122-L137
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/RankLogic.lean#L11-L50
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/RankLogic/System.lean#L15-L32
[repeat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/RankLogic/Ranks.lean#L61-L68
[input]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L17-L36
[equations]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L65-L81
[code]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/RankLogic/Codes.lean#L17-L43
[reduce]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/RankLogic/System.lean#L61-L88
[iso]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/RankLogic/Isomorphisms.lean#L18-L53
[blocks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/RankLogic/Definable.lean#L175-L214
[rounds]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/RankLogic.lean#L54-L117
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Statements.lean#L97-L101
