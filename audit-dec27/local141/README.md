# Note 141 · The exact binary decision level on up to three values

**Three is the least uniform level for binary Taylor languages on at most three values. At every level, even below three, the decision is independent of the choice of nonzero coefficient ring.** One such ring suffices. Requiring many at once, even all of them, gives the same answer. Their linear systems can have different solutions.

This checks the [domain, arity and level quantifiers][statement] of [Theorem 1.2][paper]. Both the paper and Lean pass. The paper asks for some sufficiently large level and uses every prime up to the domain bound. We restrict the arity and domain size to determine exactly which parts of that test are needed. This also extends the [Boolean comparison][bits]. The [unrestricted-language example][previous] can have different answers at level two on three values. The Taylor assumption prevents that behavior.

Here a binary language may also have unary and nullary relations. Variables may repeat in a constraint. A **test** uses one fixed collection of commutative rings with identity. For every tuple kept in one round, the next round requires the [original equations][system] separately over every ring in that collection, with common support in the current family. The fixing witness can depend on the target and the ring. We require at least one ring with $0\ne1$, except in the last row below.

| Coefficients and level | Decision |
|---|---|
| A nonzero ring included, levels zero and one | Exactly satisfiability of the constraints visible at that level |
| A nonzero ring included, level two | Independent of the collection, can accept a contradiction |
| A nonzero ring included, every level at least three | Exactly satisfiability |
| Empty collection or only zero rings, any level | Exactly the absence of a violated nullary constraint |

At levels zero and one, the visible constraints are nullary or on individual variables. After satisfying the nullary conditions, choose any allowed value for each variable under its visible constraints. One can make this choice extending each desired visible singleton separately. Point masses on these choices give witnesses. The converse follows from local consistency.

## Why the linear test can be dropped at level three

Write $Z_T$ for the assignments on scope $T$ in a nonempty family of partial solutions. **Local consistency** means that projection from $Z_T$ to $Z_U$ is onto $Z_U$ for each $U\subseteq T$ of size at most the level, with all scopes themselves within that level. In particular all sets are nonempty. This is equivalent to the source's [restriction and single-variable extension rules][consistent] by adding one variable at a time.

First, fixing a target $z$ over any nonzero ring forces all its restrictions to have mass one on the corresponding scope. This follows by summing out one variable at a time. On a larger scope obtained by adding one variable, the extensions of $z$ sum to one, so some extension has nonzero mass. The support equations give both rules. [Local.lean](Local.lean) proves the point-mass identity, local consistency and the implication for the actual iteration and stopping rule. At the other extreme any true solution passes all the tests.

Next, for these binary languages, **local consistency at some fixed level already implies a solution**. The following argument adapts the [paper's induction][induction]. We give the details since having tested every prime is a hypothesis in the original notion of stability.

1. Start with the [idempotent reduction][retract]. If $w_0$ is a Taylor polymorphism, $g(x)=w_0(x,\ldots,x)$ and $e=g^{d!}$, the map $e$ retracts onto its image. Map the family by $e$ and restrict the language to this image. On it $e\circ g^{d!-1}\circ w_0$ is an idempotent Taylor polymorphism. Identifying repeated coordinates in a constraint preserves closure and never increases its arity.
2. Use locally consistent families wherever the induction uses a stable family. They are closed under union and lowering the level. Conditioning on a tuple on $T$ costs $|T|$ levels. Indeed the conditioned assignments on $U$ are projections of tuples on $U\cup T$ having the given values, and any such tuple can be extended when another coordinate is added within budget. Coordinatewise images of products also work with a map $\sigma$ from new variables to old variables. Lift a desired image tuple to its source tuples on $\sigma(U)$, extend each to $\sigma(U')$ and project back. This uses $|\sigma(U')|\le |U'|$ even for a noninjective map. These are the operations of the [family lemmas][family].
3. Thus the largest family is closed under the operation. In a minimal counterexample, restricting to its singleton supports makes it subdirect. For a noninjective unary polymorphism, take the factorial power on each domain. Map the family and the constraints by these retractions. Compose each operation on the output side with its retraction to keep the Taylor identities and idempotence, as in Step 2 of the induction. This would shrink a domain. The [absorption and complete quotient argument][reduce] uses only the operations just proved, restriction, extension and closure under terms. The [auxiliary instance for a failure of invertibility][aux] again uses images followed by conditioning on two variables. Its constraints have at most one new variable for each old variable in a scope. Neither step introduces ternary constraints. The induction on smaller domains, with the original finite level losses, therefore still applies.
4. In the remaining [affine case][affine], the paper gives a term $m$ such that the permutations $x\mapsto m(x,a,b)$ generate a transitive $p$-group on each domain and send $a$ to $b$ for that choice of parameters. These facts precede the use of any linear fixing witness. Every nonempty closed subset is itself an orbit of its setwise stabilizer. Indeed with $a,b$ in the subset, the indicated permutation maps it into itself, hence onto itself by finiteness. Its size is a power of $p$. Since the whole domain has size at most three, a proper nonempty closed subset has size one.
5. Consequently on a pair of variables in the largest family, fixing either value leaves the other with either one possible value or its entire domain. Each such fiber is closed by idempotence and nonempty by subdirectness. Build an assignment preserving all supported pairs. To add a variable, intersect the fibers specified by the previous choices. Every two meet by extension of the old pair to the triple. Since the fibers are singletons or full, all meet. The resulting assignment satisfies every constraint as each scope has at most two variables. This replaces the final prime-field argument.

This proves bounded relational width for each fixed language in question. To spell out the connection, a nonempty $(k,k)$-minimal network has consistent projections on all scopes of size at most $k$ and covers each of them. Those projections give a locally consistent family of partial solutions, since every original constraint has at most two variables. Conversely a level-three family survives enforcing $(2,3)$-minimality. Put its sets on the added scopes of size at most three, and protect its projected tuples in each original constraint. Equal projections on the overlaps of size at most two ensure no protected tuple is deleted. Repeated variables can first be identified, adding the corresponding unary relations to the language. Now apply [Libor Barto's collapse theorem][barto], which gives relational width $(2,3)$ for every finite language of bounded relational width. This last step is an external mathematical theorem, not part of the Lean replay. It yields the upper bound of three. Higher levels restrict to three.

## Level two and signed tables

The lower example is the [six implications][example]
$$
x\to y\to z\to\neg x,\qquad \neg x\to u\to v\to x .
$$
They force both values of $x$. Each clause forbids only one pair, and the majority of three satisfying pairs satisfies the clause. All 45 initial tuples survive over the integers. For a target, complete its singleton values arbitrarily. On each pair use the corresponding point mass if allowed. If forbidden, use weight one on each of its two neighboring corners and minus one on the opposite corner. The resulting marginals are unchanged. A fixed target pair was allowed, so remains a point mass. [check.py](check.py) verifies all the equations for every target. Passing from integers to any ring preserves them. Thus no level below three works uniformly.

Here is why **no change of coefficient rings can affect the level-two decision** under the stated hypotheses, even on instances having no solution. We prove that acceptance using any collection containing a nonzero ring implies acceptance over the integers.

### What a pair support can impose

Apply the same idempotent reduction. Mapping each linear table through the retraction preserves all its fixing equations by summing over preimages. Work in the reduced instance with the largest surviving family, obtained by taking the union of all families passing the tests. For fixed target tuples, pushing their product tables through the Taylor operation gives witnesses for their coordinatewise image. Indeed marginalization commutes with that pushforward and product, and the images are partial solutions. Thus this family is closed under the Taylor operation. Its singleton supports are subalgebras.

View each pair support as a bipartite graph on its two singleton supports. There are no isolated vertices. A pair of signed integer marginal lists can be realized by weights on the edges exactly when their totals agree on every connected component. Necessity follows by summing. For sufficiency take a spanning tree per component and repeatedly put the required weight of a leaf on its one edge, subtracting it from the other endpoint. The equality ensures the remaining vertex balances. [Flow.lean](Flow.lean) checks both directions for demands in any additive commutative group. Direct the edges from rows to columns, negate the column demands and choose one representative per component. Send each vertex’s demand along a path to its representative. The signed total at each representative vanishes.

* One component requires only that both totals equal one.
* Three components force a matching of all three values on both sides. Its bijection preserves the operations in both directions, by closure of the pair support.
* Two components give a partition into two blocks on each side. The partition is preserved by the operation. For two values sharing a neighbor, applying the operation in one argument while keeping the other arguments fixed preserves the shared-neighbor property, using subdirectness to choose neighbors for the fixed arguments. Follow paths and then change arguments one at a time. Both sides have at most three values, so on a three-element side one block is a singleton. Mark that singleton, and transport all such marks along all three-element matchings, including in reverse.

Every marked element of a three-element support corresponds to a preserved partition isolating that element. **At most two elements can be marked.** An idempotent operation preserving all three such partitions is a projection, incompatible with the Taylor identities. [Cuts.lean](Cuts.lean) proves this for arbitrary arity. Briefly, whether a color wins depends only on its set of positions, by partition preservation. On a two-color word an absent color cannot win by idempotence. Comparing the same winning set with a common third color in the other positions makes winning independent of the color. Split any nonempty winning set into a singleton and its remainder, coloring the outside with the third color. One part must win. Starting from the full set gives a winning singleton, which forces that position's color on every word.

### Lifting each target to integer marginals

Choose one tested nonzero ring. For each target in the family take one fixing witness over the ring. Order the targets with the target we now want to lift **first**. For each value of each singleton variable form the vector of its singleton masses across all these witnesses. Replace it by the first entry equal to zero or one, interpreted as an integer. Such an entry exists because the value itself can be fixed. Equal vectors round equally and vectors adding to one round to complementary bits. Consequently the two-element supports already have total one. Singleton supports do too.

On each three-element support choose one unmarked reserve value. Make this choice agree under every matching. One way is to order the finitely many distinct vectors once and take the least among unmarked values. The three vectors on one support are distinct by singleton fixing, and each matching identifies the lists, including the marks. Replace the reserve weight by one minus the sum of the other two. This may be negative. It preserves every matching and every two-component total, since the singled-out element is marked. The first target retains its required singleton masses because those vectors began with the fixed point masses. [Signs.lean](Signs.lean) checks the color obstruction against the actual Taylor definition, complementary rounding and correction under a bijection.

Use the tree argument on each pair. For a target pair use its required point mass, which already has the prescribed marginals. With weight one on the empty assignment these are all the equations at level two. The same family now passes over the integers. Embed the values back into the original language, using weight zero off the image. Conversely integer tables work in all commutative rings. The argument does not assert that all deleted tuples agree across a noninjective retraction.

## Empty tests and scope

If the collection is empty or contains only trivial rings, even the empty assignment survives whenever there is no false nullary constraint. Taking all weights zero solves every requested equation since zero equals one. [Local.lean](Local.lean) proves the exact criterion. Two contradictory unary pins suffice for failure at every level, even with a Taylor operation. When dropping the prime tests at these small domain sizes, one must therefore retain local consistency or at least one nonzero coefficient ring. The original [algorithm][algorithm] always has a nonzero field.

## Replay and limits

With Lean 4.34.1 and Python 3.10 or newer, use absolute paths for the source and audit checkouts.

~~~sh
cd "$SOURCE/notes/000141-simple-tractable-csp-algorithm/lean"
lake exe cache get
lake build TractableCSP.Algorithm
lake env sh "$AUDIT/audit-dec27/local141/replay.sh" "$SOURCE" > fresh.log
diff -u "$AUDIT/audit-dec27/local141/verified.log" fresh.log
~~~

The [replay](replay.sh) combines the first three files under the native import, compiles the flow argument separately, checks [25 Lean declarations](expected.log) and compares the [integer tables](expected-python.log). The induction adaptation, application of relational width, assembly of the pair graphs and lifting argument are written proofs. This is a decision comparison. No running-time bound for an infinite collection is claimed.

[bits]: ../../v1-audit/141/README.md
[previous]: ../../levels-and-shifts/Primes.md#a-sharp-boundary-for-arbitrary-finite-languages
[example]: ../../levels-and-shifts/Primes.md#what-reaches-the-tractable-case
[barto]: https://doi.org/10.1093/logcom/exu070
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L47-L60
[algorithm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L31-L39
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/stable.tex#L29-L98
[retract]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/induction.tex#L34-L43
[induction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/induction.tex#L106-L123
[reduce]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/reduce.tex#L5-L32
[aux]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/retract.tex#L11-L23
[affine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/affine.tex#L5-L74
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Statements.lean#L17-L39
[system]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L65-L81
[consistent]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L84-L102
