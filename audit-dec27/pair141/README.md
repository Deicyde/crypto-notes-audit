# Note 141 · Which tests are necessary for binary languages?

**For every domain bound $d\ge4$, the required primes are exactly those satisfying $p^2\le d$.** At every level $k\ge\texttt{levelBound}(d,2)$ the [source algorithm][algorithm] with cutoff $b$ works uniformly on the [Taylor languages of arity at most two][main] if and only if $b$ includes all these primes. The least numerical cutoff is the **largest prime at most** $\lfloor\sqrt d\rfloor$. For example, with 16 values the least cutoff is 3, while with 25 values it is 5. The [published Theorem 1.2][paper] uses all primes through $d$, so it passes.

This is a complete Lean check of the binary criterion for $d\ge4$. The [upper bound](../limit141/README.md) is required for sufficiency. Below we give a new encoding to verify the necessity direction on the original definitions. It discharges the exact `BinaryWitnesses` hypothesis in [BinaryRings.lean](../limit141/BinaryRings.lean#L114-L139). It also verifies the conclusion of the [earlier written argument](../binary141/README.md) independently of its occurrence-based construction.

## Three formulations of the result

| Choice of tests | Exact condition for all such languages and instances at the given level |
|---|---|
| [The original cutoff](Bridge.lean#L68-L73) | Each prime with $p^2\le d$ is at most $b$. |
| [An arbitrary set of prime fields](Bridge.lean#L49-L66) | Each such prime belongs to the set. There is no restriction on extra primes. |
| [An arbitrary collection of commutative rings](Bridge.lean#L45-L47) | For each such prime, at least one tested ring has no multiplicative inverse for $p\cdot1$. Different primes can use different rings. |

A missing prime defeats every level. The language can be fixed before choosing the level. The unsatisfiable instance can grow with the level and works against **all** rings in which the omitted prime is invertible, using one common family of surviving partial assignments. This order of choices matters. No one fixed finite instance can evade arbitrarily large levels with meaningful tests.

For $d=2,3$ the square condition alone is empty, and an empty test list can accept two incompatible unary pins. The [small-domain check](../local141/README.md) treats this case separately. For arity bounds at least three the [criterion is different](../rings141/README.md).

## How three positions fit into a binary relation

Start with the source's [unsatisfiable system of equations on triples][deceptive] over the field with $p$ elements. Request its local rows at level $4k$. These rows satisfy every visible equation. Restricting to a smaller set of names permutes the rows, with multiplicity. Their number and every positive assignment count divide a power of $p$.

[Language.lean](Language.lean) uses **all ordered pairs** $(u,v)$ of old variable names as new variables. A value is a pair of field elements. Two binary relations link its first and second components to the first component at $(u,u)$ and $(v,v)$, respectively. For an old equation on $(u,v,w)$, put one binary constraint on $(u,v)$ and $(w,w)$. It reads both components of the former and the first of the latter. The language includes a relation for every coefficient tuple and right side, independently of the instance. Repeated names and zero coefficients require no exception.

A solution would give a solution to the old system by reading the diagonals. Conversely, an old row satisfying the visible equations implements the new constraints on the pairs it covers. All relations are preserved by coordinatewise $x-y+z$, and the Lean proof verifies the Taylor identities and the $p^2$ domain count directly.

## Why fixing a pair cannot distort the counts

[Rows.lean](Rows.lean) takes the union of the endpoints of a set of pairs. At most $2k$ pairs involve at most $4k$ old names. The new row for these pairs reads their values from a single old row on this union. Restrictions still fit because inclusion of sets of pairs implies inclusion of their endpoint sets.

For any supported paired assignment, take one compatible old row and restrict it to the endpoint set. Another row realizes the paired assignment **exactly when** it agrees with that restriction. Every endpoint appears in at least one requested pair, even when some pairs overlap or lie on the diagonal. Thus the entire count is one old count. Mere positivity would not suffice, since a sum of invertible counts need not be invertible.

[Bridge.lean](Bridge.lean) uses the original [support and counting definitions][support]. At level $k$, a fixing target and a table entry together use at most $2k$ pairs. The [conditioning proof](../rings141/Condition.lean#L20-L50) gives all three of the original [fixing requirements][fixes] against the same family by dividing by the target count. That count divides a power of $p$, so it is invertible in every ring under consideration. The family is nonempty, is legal and survives the source's iterated deletion rule.

## Replay and scope

Use a checkout at `a9d52cd52f439085d5bcb306a8c318cd258878e9`, Python 3.10+, elan and Lean 4.34.1. From this directory, with `SOURCE` set to the absolute checkout path, run

~~~sh
review=$PWD
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build TractableCSP.Multisorted TractableCSP.AffineCase TractableCSP.TaylorAlgebras \
  TractableCSP.Votes TractableCSP.UnaryPolymorphism TractableCSP.Induction.Retraction \
  TractableCSP.Languages TractableCSP.Statements TractableCSP.Siggers TractableCSP.LichterPago.Tseitin
lake env sh "$review/replay.sh" "$SOURCE" > "$review/replayed.log"
cmp "$review/replayed.log" "$review/verified.log"
~~~

The [runner](replay.sh) uses [bundle.py](bundle.py) to reconstruct the two adapted upstream proofs, compare the earlier projection and transfer excerpts, and concatenate nine modules in dependency order. It collects upstream imports at the start, removes imports between the audit files and closes section boundaries. The [expected reports](expected.log) and [fresh replay](verified.log) include 31 from the upper bound, six from the earlier conditioning file and 16 for this construction. The original upstream modules are imported, including the expander existence proof. There is no complexity claim for executing an infinite collection of tests. These results concern decisions. They do not say that each individual surviving tuple extends to a solution.

[algorithm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L84-L94
[fixes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L67-L80
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Statements.lean#L17-L35
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L42-L62
[deceptive]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/LichterPago/Tseitin.lean#L157-L187
[support]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/LichterPago/LocalDistributions.lean#L15-L63
