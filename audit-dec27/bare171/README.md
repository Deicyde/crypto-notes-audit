# Note 171 · The minimum depth for the authors’ complete example is two

**With probability tending to one, the random formulas in Theorem 1.1 have no depth-one refutation of any size in the very system the authors use to exhibit completeness. They do have depth-two refutations in that system.** This holds throughout the stated range of widths and clause counts, including the example with $n^2$ clauses of width $\lfloor\log_2 n\rfloor$.

The [earlier comparison](../../v1-audit/171/Review.md) constructed two complete systems by adding rules or requiring an extra premise. Here we keep [Shoenfield’s rules][rules] exactly as used in the [source tests][tests]. We find no error in [Theorems 1.1 and 1.2][statements]. They bound the size of **every** refutation at a specified depth. Completeness guarantees refutations at *some* constant depth, which can depend on the system. For this example, the depth-one size bound is vacuous on the typical sample. The depth-two bound applies to proofs that exist.

## A finite statement

Let every input clause have $k\ge3$ literals on distinct variables. Suppose two distinct clause lists share at most $k-2$ variables. Exact repeats are allowed. Then

* Shoenfield’s system admits no refutation of depth at most one, even with arbitrary substitutions, new variables and repeated copies of literals.
* If the input is unsatisfiable, the minimum depth is exactly two. The upper bound works for every finite unsatisfiable CNF without the width and overlap conditions.

[Sample.lean](Sample.lean#L56-L75) checks both assertions together on the [original sample type][sample] with [the source’s conversion to natural-number variables and depth test][defs]. The core argument works with any list of additional defining connectives allowed by `shoenfield`. Taking the full basis gives precisely the complete example in the note.

## Why no depth-one proof exists

A support is the set of variables appearing in a formula, irrespective of signs. Call a set $S$ **local** if, for every variable $v$, at most one distinct input clause has support inside $S\cup\{v\}$. Every input support is local. Otherwise a distinct clause would share at least $k-1$ variables with that input. Every set of at most two variables is also local. With one more variable it has room for at most three, so two different clauses fitting there would have to use the same three variables. Locality passes to subsets.

Suppose an assignment satisfies every input clause supported in a local $S$. It can be extended from $S$ to $S\cup\{v\}$ while satisfying all input clauses supported there. One new clause might become fully supported. If so, it contains the fresh variable $v$, so choose its value to satisfy that clause. This possibility matters when $S$ already contains all but one variable of a row. [Local.lean](Local.lean) checks this extension, locality and equality of supports under [the permissive hypothesis rule][copy].

Call a formula **valid on its support** if it is true for every assignment satisfying just the input clauses supported there. An atom below means a variable or constant with any number of negations. A right suffix is obtained by following the right operand of a syntactic $\lor$ one or more times, stopping at any other connective. In particular a syntactic implication stops this operation, even though the depth test expands it.

[Invariant.lean](Invariant.lean) and [Bare.lean](Bare.lean) prove the following three statements together for each line of a depth-one derivation.

1. A line with local support is valid on its support.
2. A line $p\lor Q$ with $p$ an atom and $Q$ of local support is valid on its support, even when the whole support is nonlocal.
3. Every **nonlocal** right suffix of the line satisfies condition 2 whenever it has that form.

The constant zero violates condition 1. Its support is empty and the input has no empty clause.

**The depth constraint.** In a cut from $u\lor Q$ and $\neg u\lor R$ to $Q\lor R$, the pivot $u$ must be an atom. Otherwise, after pushing negations inward, one of $u$ and $\neg u$ has a conjunction at its root. Under the outer disjunction that would create a second layer. [Pivot.lean](Pivot.lean) checks this directly for [the Lean depth][depth], which [agrees with the paper’s translation][compare].

**Cut, condition 1.** Let $S$ be the local support of $Q\lor R$. Extend an assignment on $S$ as above to include the pivot, using the same extension for both premises. Their right operands have local support. Condition 2 gives the truth of both premises, so the conclusion holds. Changing the pivot outside $S$ cannot affect it.

**Cut, condition 2.** For a nonlocal conclusion $p\lor Q$ as in condition 2, the premises have the form $u\lor p$ and $\neg u\lor Q$. The first is a tautology by condition 1, since it mentions at most two variables and no clause fits there. The atom $p$ contains a variable, since otherwise the conclusion would be local. Thus $u$ uses at most that same variable. If it used a different variable, the two atoms could be made false independently. The second premise is valid by condition 2 and uses only variables of the conclusion. The two premises now give the desired implication. Proper right suffixes after cut are inherited from the second premise.

**The other core rules.** In expansion from $Q$ to $P\lor Q$, either condition requiring validity gives locality of $Q$, and the new right suffix $Q$ was a whole line. Left association preserves support and meaning. Its conclusion $(P\lor Q)\lor R$ cannot have an atomic left operand, and the suffixes starting at $R$ were already suffixes. For contraction from $P\lor P$ to $P$, condition 1 transfers by equality of supports. For condition 2 with nonlocal $P$, use condition 3 on the earlier line. Its right operand was exactly $P$. This is why the proof tracks suffixes.

**Hypotheses and axioms.** Input copies have local support and each is equivalent to its original clause. Every axiom instance is sound. We must also check its right suffixes. In excluded middle $\neg P\lor P$, both polarities must fit under a disjunction, so $P$ is an atom. The same argument applies to the right operand of $\neg(P\land Q)\lor P$ and $\neg(P\land Q)\lor Q$. The third defining axiom for conjunction has a conjunction under a disjunction. The third for implication has a negated implication there, which also creates a second layer. The first two for implication have an implication as the right operand, so there is no further syntactic disjunction to inspect. The constant axioms have no right suffix. [The rule-by-rule dispatch](Bare.lean#L44-L102) includes all these cases.

## How depth two suffices

The original five core rules allow commutation from $A\lor B$ to $B\lor A$ by cutting with $\neg A\lor A$. For a disjunction $A$ of literals and zero, this excluded middle has depth at most two. Commutation, left association and another commutation give

$$
(X\lor Y)\lor P\quad\Longrightarrow\quad
P\lor(X\lor Y)\quad\Longrightarrow\quad
(P\lor X)\lor Y\quad\Longrightarrow\quad Y\lor(P\lor X).
$$

For each assignment, take the list of its false literals in variable order. Some input clause is false. Copy its literals in that order, keeping just one of each as the [hypothesis rule][copy] allows. Append zero by expansion and commutation. Keep the unprocessed part on the left and the accumulated disjunction $P$ on the right, initially zero. If the next literal $X$ is present, use the displayed transformation. If it is missing, expansion and left association first turn $Y\lor P$ into $(X\lor Y)\lor P$. Transfer a last singleton by commutation. Once the clause is exhausted, append any missing literals by expansion and commutation.

The result starts with zero and appends each false literal on the right. Commute the last literal to the front in the two branches differing on the last variable. Cut, then contract the two equal remainders. Repeating this gives zero. For an empty input clause zero is already available. [Two.lean](Two.lean) verifies the construction with the original core rules. Number the $n$ distinct variables consecutively for this construction and substitute the original names back at the end. There are at most a constant times $n+1$ lines per assignment, each with $O(n+1)$ symbols, and fewer than $2^n$ pairings. This gives an upper bound of $O((n+1)^2 2^n)$ symbols. This size accounting is a written argument.

## Apply the two theorems

For [Theorem 1.2][paper], fixed $q$ and $k\ge\varepsilon\log_2 n$ give $k\ge\max(3,q+2)$ eventually. The impossibility at depth one needs neither the degree condition nor unsatisfiability. For every unsatisfiable example meeting all the hypotheses, the theorem’s depth-two bounds on both distinct subformulas and total size apply to actual refutations. Arbitrary natural-number names cause no problem. Take a finite bound above all names for the upper construction.

For Theorem 1.1, take $q=k-2$ in the [source’s finite overlap estimate][prob]. For $3\le k\le n$, $m\ge n2^k$, the probability that the sample is unsatisfiable **and** has minimum refutation depth two is at least

$$
1-(2/e)^n-m^2(k^2/n)^{k-1}.
$$

Indeed a fixed assignment survives with probability $(1-2^{-k})^m\le e^{-n}$. Sum over $2^n$ assignments. For a pair of distinct draw positions, fix the first support and choose any $k-1$ of its variables. The second draw contains that set with probability at most $(k/n)^{k-1}$ by sampling without replacement. There are $k$ choices of the set, giving at most $(k^2/n)^{k-1}$ for the pair. Counting repeated positions with identical clauses as possible failures here only enlarges the bound. No independence between unsatisfiability and overlap is needed.

In the paper’s range $m=n^{O(1)}$ and $k=\Theta(\log n)$. The overlap error is $\exp(-\Omega((\log n)^2))$. Alternatively the [joint event used by the original proof][joint] gives a fixed $q$ with high probability, which also suffices. At depth two the [main theorem][main] rules out each fixed polynomial size bound with probability tending to one. These statements concern Shoenfield’s particular rules. [Other fixed complete systems](../../v1-audit/171/Review.md) can already refute these same inputs in depth one.

## Replay and scope

From this directory in a checkout of the audit repository, use Git and Lean 4.34.1 through elan.

```sh
sh replay.sh /path/to/crypto-notes > run.log
cmp run.log verified.log
```

The [runner](replay.sh) reads the pinned Git objects, compiles nine unchanged shared modules including [Shoenfield’s full completeness proof][complete], and rechecks the [earlier comparison](../../v1-audit/171/Depth.lean) with its 12 reports. The six new files give [33 reports](expected.log), matched by the [clean replay](verified.log). The runner rejects warnings and proof placeholders. [sample.sh](sample.sh) copies the five declarations for samples, input conversion and depth from the two source files, with local notation for natural numbers. No Mathlib build is required.

The [list overlap test](Sample.lean#L9-L34) counts the entries of the first support occurring in the second. On distinct-variable rows this is the cardinality of the [source’s finite-set intersection][sets]. [Sample.lean](Sample.lean#L36-L69) proves that the sampled supports have no repeats and transfers unsatisfiability from finite variables to natural-number names. The identification with the Mathlib cardinality, probability and asymptotics are written arguments. The replay proves the finite depth classification and does not recompile the original asymptotic lower bounds.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/tex/intro.tex#L13-L28
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Statements.lean#L13-L34
[tests]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Tests.lean#L22-L37
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Definitions.lean#L16-L31
[compare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Tests/Depth.lean#L54-L67
[prob]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/RandomFormulas.lean#L69-L94
[joint]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/RandomFormulas.lean#L187-L194
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Main.lean#L78-L95
[rules]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege/Shoenfield.lean#L22-L41
[complete]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege/Shoenfield.lean#L176-L191
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/FregeDepth.lean#L21-L41
[copy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege.lean#L48-L88
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/RandomCNF.lean#L12-L24
[sets]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Expansion.lean#L8-L12
