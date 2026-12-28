# Note 141 · Exactly which coefficient rings suffice?

**For relations of arity at most $r$, with $r\ge3$, there is a necessary and sufficient condition on a fixed collection of commutative rings with identity.** For every prime $p\le d$ there must be at least one ring in the collection where $p$ has no multiplicative inverse. With this condition the very same levels certified by Theorem 1.2 work for the modified algorithm. If the condition fails then **no level works** uniformly for the given bounds. For instance, the single ring of integers suffices. With prime fields alone this says every prime through $d$ is indispensable.

This completes the [earlier written classification](../primes141/README.md) with a Lean proof against the source definitions of the algorithm and of correctness at a level. We supply the source's conclusion as an explicit hypothesis for the sufficient direction. Necessity does not need it. This sharpness result concerns a change to the test in Theorem 1.2. The original list satisfies the condition.

**The prime list in Theorem 1.2 is sharp for arity at least three.** Fix any prime $p\le d$. At every level $k$ there is one unsolvable instance on $p$ values with a Taylor polymorphism that survives testing **all primes other than $p$ together**. Even testing all commutative rings in which $p$ is invertible together leaves survivors. This includes primes larger than $d$, all powers of primes different from $p$, and the rationals. The instance can depend on $p,k$. The same instance works for every upper cutoff on the other primes.

This is a necessity check on the [paper's theorem][theorem] and its [Lean quantifiers][statement]. The original algorithm includes $p$ and passes this check. The [upstream example][example] already establishes failure for a cutoff strictly below $p$. Its proof uses the inequality only to obtain coprimality. We check what happens when an interior prime is omitted while keeping the domain bound legal, even if every larger prime is added.

## What is changed

[Condition.lean](Condition.lean) uses the source's [partial solutions, fixing equations, iteration and stopping rule][algorithm]. For every target still present in each round, the modified predicates require the actual `Extendable` test against the **same current family**.

| Predicate | Coefficients required simultaneously |
|---|---|
| Source `Accepts k d` | $\mathbb F_q$ for every prime $q\le d$ |
| `OmitAccepts p k d` | $\mathbb F_q$ for every prime $q\le d$ except $p$ |
| `OtherPrimesAccept p k` | $\mathbb F_q$ for every prime $q\ne p$ |
| `UnitAccepts p k` | Every commutative ring $R$ with $p\cdot1_R$ a unit |

The last two are mathematical tests with infinite quantification. No implementation or running time for them is asserted. A fixing witness may depend on its target and ring. All tests require mass one at the target and zero at every other assignment on its scope. Merely passing an unfixed test would be weaker.

## When the collection suffices

[Family.lean](Family.lean) defines `Works` by taking the [source's `CorrectAt` predicate][statement] and changing only the coefficient tests. In particular the level precedes the language, domain and instance. The tests run against the same current set of partial assignments.

1. Let $p$ be a prime in the required range. Take a chosen ring $R$ where $p$ is a nonunit. The ideal $pR$ is proper, so $R/pR$ is a nonzero vector space over $\mathbb F_p$. The vector $1$ is nonzero. Choose a linear functional sending that vector to $1$. Composing with the quotient gives an additive map $f:R\to\mathbb F_p$ preserving $1$. [Projection.lean](Projection.lean) constructs this map without any finiteness requirement on $R$.
2. Apply $f$ to every weight in a successful fixing test. All [four conditions][system] use only sums, zero and one. Multiplication of two weights never occurs. Thus `transfer` in [Family.lean](Family.lean) gives the original prime-field witness. For instance the ring of four elements that is a field has no unital ring homomorphism into the two-element field, yet an additive map preserving one suffices.
3. If the modified procedure accepts, its nonempty surviving family passes all original tests against itself, so the [original criterion][criterion] implies acceptance. Conversely a true solution gives a family with integer witnesses by [the source proof][true]. Its weights transfer to any ring by integer casting. At every level where `CorrectAt d r k` holds, this proves the required equivalence for the modification.

## One common family of witnesses

[Native.lean](Native.lean) uses the pinned [unsolvable flow system][tseitin] at level $2k$. Its [local distributions][looks] are finite lists indexed by one row type. Restricting the list on a larger scope gives the list on the smaller scope up to permutation. The row count and the count of each supported tuple divide $p^n$ for the instance size parameter $n$.

Keep supported tuples on at most $k$ variables. This is a nonempty subset of the initial partial solutions. For a target $z$ on $T$ in that family, its row count $N(z)$ is a unit in every ring tested by `UnitAccepts` because it divides a unit. To assign weight to $y$ on $U$, count rows on $U\cup T$ agreeing with both $y$ and $z$, then multiply by $N(z)^{-1}$. This includes incompatible pairs, whose count is zero. These scopes have size at most $2k$. In fact, for each target this is one nonnegative rational witness with power-of-$p$ denominators. The same integer numerators and invertible denominator specialize to every test ring.

* Summing over a new variable partitions those rows. Restriction preserves the resulting counts, even when the new variable already belongs to $T$.
* Any row contributing to $y$ restricts to a supporting row for it.
* On scope $T$, only $z$ can contribute and its normalized weight is one.

This direct proof of `condition_any` removes the finite-ring hypothesis of the [source's conditioning lemma][condition]. It uses [row compatibility][rows] without constructing a global distribution. The same family passes every target test against itself. By the [source's fixed-point criterion][iteration] and [monotonicity][mono] it survives the entire iteration. Since $p$ is a unit modulo every other prime, this proves the three conclusions of `one_instance` with the instance chosen first.

In particular, if the chosen collection misses some $p$ in the condition, a single unsolvable instance survives the entire collection at that $k$. The language is admissible because its domain has size $p\le d$ and its arity is three. The `necessary` theorem formalizes the contradiction and `eventually` combines both directions, with the threshold chosen before the ring collection.

## What happens with the omitted prime restored?

For $k\ge3$ even the empty target cannot pass the initial test over $\mathbb F_p$ on this instance. To see this, any fixing witness has total mass one on every scope, by marginalization to the empty scope. Assign each variable its weighted average in the singleton distribution. On the scope of any equation the corresponding weighted averages are the same by marginalization. All tuples of nonzero weight satisfy that equation, so their affine combination does too, including when a variable repeats. This would solve the instance. This final argument is written mathematics. It explains why the examples at arbitrarily high levels test the prime list independently of small-level failures.

The language and proof that $x-y+z$ is a Taylor polymorphism are copied verbatim from [Examples.lean lines 92–103][language] under the [CC0 option][license]. The language consists of ternary affine equations and works at every level. Its size and arity put it in the range $d\ge p$, $r\ge3$. For arity two the [separate binary construction](../binary141/README.md) proves necessity of each prime with $p^2\le d$ for prime-field tests at every level at least two. The [subsequent general upper bound](../limit141/README.md) resolves the remaining binary case at the certified levels. See also the [small-domain result](../local141/README.md) for two and three values.

## Replay

With absolute paths, a clean source checkout at `a9d52cd52f439085d5bcb306a8c318cd258878e9` and Lean 4.34.1, run

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build TractableCSP.Statements TractableCSP.Algorithm TractableCSP.LichterPago.Tseitin
lake env sh "$AUDIT/audit-dec27/rings141/replay.sh" "$SOURCE"
~~~

[The script](replay.sh) checks the revision and copied excerpt, compiles all four audit files in a fresh directory with warnings treated as errors and compares [sixteen axiom reports](expected.log). The [replay log](verified.log) records the check. The files import the source modules for the algorithm, the row lists and the flow construction. They do not rebuild the full dichotomy theorem.

[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L58-L62
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Statements.lean#L17-L28
[algorithm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L65-L95
[example]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Examples.lean#L105-L123
[language]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Examples.lean#L92-L103
[tseitin]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/LichterPago/Tseitin.lean#L157-L185
[looks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/LichterPago/Tseitin.lean#L20-L24
[condition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/LichterPago/LocalDistributions.lean#L103-L140
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/LichterPago/LocalDistributions.lean#L15-L26
[iteration]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Deletion.lean#L37-L44
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Algorithm.lean#L19-L31
[license]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/README.md#L5
[system]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L68-L81
[criterion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Algorithm.lean#L27-L31
[true]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Algorithm.lean#L39-L63
