# Note 141 · A tuple that survives the whole algorithm and disappears one level later

**At the exact level printed in Theorem 5.2, Algorithm 1 can permanently retain a partial assignment with no global completion. Increasing the level by one deletes it in the first round.** This happens with binary constraints on a tree and only three possible values per variable. The algorithm correctly accepts at both levels.

The [earlier example](../../v1-audit/141/Review.md#a-witness-at-the-papers-level) rules out lifting one chosen stable family unchanged. Its special tuple has three completions in the actual instance. Could we instead rerun the algorithm, take the **largest** surviving family and lift that? The new example rules out that argument too. No higher stable family of partial solutions can even contain the distinguished tuple.

This sharpens the analysis of [finding 37](../../levels-and-shifts/Levels.md). It leaves [Theorem 1.2][main] and [Theorem 5.2][paper] intact. The first decides existence and the second guarantees a solution somewhere in the instance. Neither promises that every surviving tuple extends to one.

## The instance

Fix any integer $k\ge 3$. Take leaves $x_1,\ldots,x_k$ and path variables $a_2,\ldots,a_{k-1}$, all in $\{0,1,2\}$. Impose these binary constraints.

| Variables | Rule |
| --- | --- |
| $x_1,a_2$ | $x_1=0$ if and only if $a_2\ne 2$ |
| $a_i,x_i$ for $2\le i< k$ | A state of 0 requires $x_i=0$. A state of 1 requires $x_i\ne0$. A state of 2 permits any value. |
| $a_i,a_{i+1}$ for $2\le i<k-1$ | Allowed pairs are $(0,0),(0,1),(1,2),(2,2)$ |
| $x_k,a_{k-1}$ | If $x_k=0$, then $a_{k-1}\ne0$ |

The variable graph is a tree with $2k-2$ vertices, $2k-3$ edges and maximum degree three. Coordinatewise maximum preserves all four relations. It is commutative and idempotent, so these are Taylor algebras. [Path.lean](Path.lean) checks the relations and [Game.lean](Game.lean) packages them into a constraint language and an instance using the [source definitions][defs].

For a leaf assignment with first nonzero position $j$, set $a_i$ to 0, 1 or 2 according as $i<j$, $i=j$ or $i>j$. This solves the instance. The first two leaves force the first state and each subsequent leaf and preceding state force the next. Consequently the extension is unique. Each variable takes all three values among the $3^k-1$ solutions.

Write $z$ for all leaves set to zero, leaving every path variable unassigned. No edge lies wholly among the leaves, so $z$ is initially legal. Its only possible sequence of states is all zeros, violating the last edge. For $k=3$ this is already visible on the three edges of a star.

## Why every round keeps it at level k

Keep $z$ together with every restriction of every actual solution to at most $k$ variables. Every such restriction has an immediate witness for the [linear test][rules] given by its solution. The remaining task is to fix $z$ with weights whose projections assign zero to every excluded tuple.

Let $T$ be the set of leaves. For each $S\subseteq T$, let $H_S$ have ones on $S$ and zeros everywhere else. For nonempty $S$ let $G_S$ be the solution with those same leaves. Choose $G_\varnothing$ arbitrarily with zero leaves. Write $[u]$ for a unit weight at $u$. Use the following signed table.

$$
[G_\varnothing]+\sum_{S\subseteq T}(-1)^{|S|}\big([H_S]-[G_S]\big).
$$

* On the leaves, each pair cancels. The first term leaves precisely unit weight at $z$.
* Every other scope of size at most $k$ misses some leaf. Pairing subsets which differ at that leaf cancels all $H$ terms after projection. The term for $G_\varnothing$ cancels the initial term. All remaining rows are projections of genuine solutions.

The weights add consistently under projection. The argument works over any commutative ring, in particular modulo every prime tested. [Witness.lean](Witness.lean) checks this cancellation for general choices of the two leaf values and completions. [Rounds.lean](Rounds.lean) and [Leaves.lean](Leaves.lean) prove by induction that the retained family is included after every round starting from all partial solutions. There is no assumption that the algorithm starts from a specially selected family.

## Why a single round suffices at every higher level

Suppose the [source system][system] fixes $z$ at level $k+1$. Adjoin $a_2$, then forget $x_1$. Next adjoin $a_3$, then forget $a_2$. Continue replacing the previous state this way, retaining $x_2,\ldots,x_k$. At most $k+1$ variables are present at once.

One must rule out cancellation even above a row that has weight zero. For **every** old row there is at most one permissible value of the new state. Initially this follows from $x_1,x_2$, and subsequently from $a_i,x_{i+1}$. Thus every zero row has only zero-weight extensions. The unit row must have a legal extension of weight one, or the marginal equation already fails. Forgetting the old variable preserves the unit weight at a single row. All forced states along this row are zero. At the last edge that is impossible.

[Slide.lean](Slide.lean), [Chain.lean](Chain.lean) and [Window.lean](Window.lean) prove this with the actual marginal and support equations, even when support is allowed on **all** initially legal rows. Failure modulo 2 suffices. Any higher-level witness would restrict to one at $k+1$. [Result.lean](Result.lean) specializes the result and [Final.lean](Final.lean) uses the [termination proof][stop] to compare the largest fixed points and prove acceptance at both levels. This is the family notion used in [Lemma 4.4][stable]. The formal statement uses the single-domain algorithm. The [multisorted formulation][multisorted] instead uses tables of representatives, whose multiplicities modulo a prime give the same marginal equations.

## The exact gap and its consequence

Take $d=3$ and $r=\ell=2$. The [count of idempotent binary Taylor tables](../../v1-audit/141/Review.md#check-the-actual-size-of-the-gap) is $M=3+3\cdot2+27=36$. The [paper][paper] gives $K=2(2^3\cdot2)^6=33{,}554{,}432$ and $N=9$. The [Lean theorem][original] substitutes an [upper bound][bound] of $2^d d^{d^\ell}=157{,}464$ for $M$.

| Level used on the same instance | Fate of $z$ |
| --- | --- |
| Printed threshold 33,554,756 | Survives every round |
| 33,554,757 | Deleted immediately |
| Upstream formal threshold 34,971,608 | Deleted immediately |

The stronger assumption in the formal theorem cannot be obtained by requiring a higher stable family to retain the lower survivors. The [separate induction](../../levels-and-shifts/Paper.lean#L39-L46) proves the printed result by reducing the required height. The [main source proof][proof] can simply use its larger level. The example gives identical yes answers at every level and imposes no lower bound on the level required for correct decisions.

## Replay and limits

Use Lean 4.34.1 with Mathlib from the pinned project. In a Git checkout at the pin with the [shared dependencies][setup] installed, start in the directory containing this review and run

```sh
review=$PWD
repo=/path/to/crypto-notes
(cd "$repo/notes/000017-index-of-encryption-and-complexity-notes" && lake env sh "$review/replay.sh" "$repo") > run.log
cmp run.log verified.log
```

[replay.sh](replay.sh) checks [Path.lean](Path.lean) and a combined file in a fresh directory. [extract.py](extract.py) reads the unchanged declarations from [Definitions][defs], [Deletion][stop], [PartialAssignments][parts] and [Pseudodistributions][rows] directly from Git. It selects Mathlib imports and appends the audit proofs. The [62 axiom reports](expected.log) include `Path141.gap`, `Path141.first_higher`, `Path141.printed` and `Path141.separation`. The latter proves acceptance, opposite final membership and impossibility of completion for arbitrary $k\ge3$, higher level and prime cutoff at least two. The numerical instance is a specialization of a symbolic proof.

The graph description, exact solution count, table count and connection to the multisorted representation are written arguments. This replay does not rebuild the full induction. Separately, [test.py](test.py) enumerates all ternary leaf assignments for $k=3,\ldots,7$, counts completions dynamically, checks the signed table on 4,441 scopes and tests 14,769 inputs to the state transitions. See [the finite transcript](test.log) and [combined output](verified.log).

[rules]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L21-L38
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L48-L59
[stable]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/stable.tex#L29-L49
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/induction.tex#L23-L31
[original]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Induction.lean#L147-L155
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Induction/ListOfAlgebras.lean#L51-L64
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L9-L104
[system]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L61-L94
[parts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/PartialAssignments.lean#L5-L23
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Algorithm/Pseudodistributions.lean#L11-L58
[stop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Deletion.lean#L10-L46
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Main.lean#L25-L58
[multisorted]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/StableFamilies.lean#L20-L43

[setup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/README.md#L1-L18
