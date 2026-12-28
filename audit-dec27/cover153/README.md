# Note 153 · How much can the table length matter at the top of the width range?

**Theorem 1.1 survives the check.** The [matching statements][matching] follow from [the graph separation construction][lower]. Corollary 5.2 goes back to that graph in both [its graph version][simple] and [its padded version][explicit]. Neither uses the bit-table proposition as an assumption. The latter reuses the proof technique with a different alphabet. See also the [length check](../matching153/README.md).

The [earlier comparison](../../v1-audit/153/Tables.md) gives a sharp example where the same table length two works at 20 variables and misses the bound by one at 21. The [paper][paper] and [Lean proof][construction] both allow much larger tables. Lean chooses $J=2^{50\lceil4/\eta\rceil+5}$, uniformly for $v\ge3$. The paper fixes a clause bound $w$ before taking $v$ large. The [Lean statement][statement] has no such bound. Its [strategy lemma][width] works even with long clauses. This check found no failure of either guarantee.

Here is an independent test of the changes in hypotheses. Write $s=\lfloor\eta v\rfloor$ and assume there is **no** resolution refutation of width at most $s$. In the table, $v\ge5$.

| $s$ | Consequence for the actual search problem |
|---|---|
| $v$ | No correct rectangle DAG exists. |
| $v-1$ | Every positive table length, including one, already forces more than $2^v$ nodes. |
| $v-2$ | Every table length at least two suffices. At this boundary a formula can have every clause on at most $\lceil(v+1)/2\rceil$ names. |

These are finite implications. The last two rows describe a window near $\eta=1$ that changes with $v$. They do not justify substituting tiny tables for the general fixed-$\eta$ result.

## The top two values

The [clause width][cnf] counts literal occurrences. The [inference rules][rules] use list inclusion, so an initial clause can enter the proof with duplicate literals removed. A [derivation][deriv] lists its newest line first. These distinctions matter even for a one-line proof.

For $s=v$, [Width.lean](Width.lean) proves that **every** unsatisfiable formula has a refutation of width at most $v$. At each assignment use a false clause and enlarge it by inclusion to the list of all $v$ false literals. Resolve the sibling lists up to the empty clause. The [existing completeness result][complete] states a length bound. Here we check the width of every line. If the formula is satisfiable, any satisfying assignment can be encoded with fixed positions, zero tables on one side and constant tables on the other. The [DAG solution lemma][solution] would give a false clause at that assignment, a contradiction. This also checks why omitting unsatisfiability in Lean is safe.

For $v>0$, [Top.lean](Top.lean) proves the exact equivalence

$$
\text{no refutation of width }\le v-1
\quad\Longleftrightarrow\quad
\exists x\quad\text{every clause false at }x\text{ mentions every variable}.
$$

If such an $x$ exists, no line of width below $v$ can start from a clause false there. Every inference preserves truth at $x$. Conversely, if there is no such $x$, pick a false clause missing some name at each assignment. It fits inside a false list of length $v-1$. Fix all but one variable. Resolve the two short witnesses for the two completions directly to the list of false literals on the fixed variables. The rules permit a premise that omits the pivot. Resolve the remaining tree as before.

For this $x$, any clause false there determines the entire assignment. In the [actual share model][gadget], fix all positions to the same valid index. For each bit string $a$, take constant tables encoding the pair $(a,a\oplus x)$. One leaf cannot contain two of those pairs. Crossing the row of one with the column of the other changes the assignment and makes the common answer impossible. A pair encoding any other assignment needs a further leaf. [Pair.lean](Pair.lean) proves the strict inequality by injecting the $2^v$ strings into the cover indices and exhibiting a missed index. For a DAG, use its leaf rectangles and empty sets at internal indices. Root coverage followed by descent through strictly decreasing indices gives the required cover, as in [the upstream argument][solution]. This last conversion is on paper.

## One step lower

Here is a separate written argument for the third row. Set $w=v-2$. A formula with a DAG is unsatisfiable. There is some assignment $x$ at which every false clause has at least $\lceil(v+1)/2\rceil$ distinct names.

Suppose otherwise. Retain all clauses on at most $\lfloor v/2\rfloor$ names and normalize by removing duplicates and tautologies. The result is still unsatisfiable by assumption. It still has no width-$w$ refutation, since an initial inclusion from a normalized clause works unchanged for its original. The normalized width is at most $w$, so [the full consistency equivalence][width] gives a [strategy][strategy] with $v-1$ slots.

Take the cube edges whose $v-1$ common coordinates form strategy positions, allowing any order of distinct names. At least one exists by extension from the empty position. Write $D(x)$ for the directions of those edges incident to a vertex $x$. If $xy$ is an edge in direction $i$, then

* $i$ belongs to both $D(x)$ and $D(y)$.
* Every direction $j\ne i$ belongs to at least one of them. Forget $j$ from the common position and ask $i$. The answer gives an edge in direction $j$ incident to one of the two endpoints.
* Any clause false at $x$ contains every name in $D(x)$. Omitting one would already falsify the clause in the corresponding strategy position.

Thus the two endpoint support sizes sum to at least $v+1$. Both endpoints have a false retained clause, contradicting their maximum size. This proves the assertion about $x$.

Condition on the output of the gadget being $x$, independently per coordinate. For one coordinate, among the $J^2 2^{2J-1}$ equally likely pairs yielding its designated bit, a monochromatic rectangle has at most $2^{2J-2}$ pairs. Indeed if the two index sets have sizes $a,b>0$, at most $a2^{J-b}$ rows and $b2^{J-a}$ columns are possible. Use $z/2^z\le1/2$ for positive integers $z$. A leaf meeting the conditioned inputs forces the bits on every variable of its answer. Containment in the product of its projected rectangles bounds its conditional mass by $(2J^2)^{-\lceil(v+1)/2\rceil}$, even for correlated rows. At $J\ge2$ the reciprocal already exceeds $2^v$.

## Sharpness of the support estimate

Let $t=\lfloor v/2\rfloor$. Use all positive clauses on $v-t$ names and all negative clauses on $t+1$ names. These demand at least $t+1$ and at most $t$ ones. Each input has a false clause of size at most $\lceil(v+1)/2\rceil$. The width is exactly $v-1$. The upper bound follows from the equivalence above. For the lower bound, take all partial restrictions of the common positions of cube edges between weights $t$ and $t+1$. Each full position has $t$ ones and $v-t-1$ zeros. It falsifies no clause. To ask for a missing name, keep the same edge if the name is fixed on it. Otherwise some other fixed name has been forgotten. Move to the edge in that direction incident to the endpoint that preserves the two counts. Repetitions and reordering are harmless if the strategy includes all lists contained in each common position. Now apply [the strategy lower bound][width].

For odd $v=2k-1$ the extremal formula is unique up to input flips, order, repetitions and tautologies **when all normalized clauses have size at most $k$**. In the edge proof both degrees must equal $k$ and the only shared direction is $i$. Crossing an active edge replaces the set of directions by its complement plus $i$. Flip input bits so that at one vertex its active directions are exactly its zeros. They become exactly the ones at the next vertex, and so on. All vertices in the two middle layers follow, since two subsets of size $k-1$ are connected by exchanges through size $k$. Each such vertex forces its unique possible false clause on the active directions. No other normalized clause of width at most $k$ can occur. Its falsifying subcube has at least $k-1$ free names and at most $k$ fixed ones, so meets one of those two layers.

## Replay and limits

Run `sh replay.sh /path/to/crypto-notes` here with Python 3.10+, Git and Elan with Lean 4.34.1. The [runner](replay.sh) checks the revision and source trees, builds a temporary Std module via [extract.py](extract.py) with the original CNF, derivation, inference, share, gadget and search definitions, and compares [24 axiom reports](expected.log) and [finite test results](expected-python.log). No upstream Mathlib project build is needed.

[Extreme.lean](Extreme.lean) checks the numerical inequalities and the exchange of direction sets under explicit hypotheses. The strategy, uniqueness and conditional probability arguments are written deductions. [check.py](check.py) tests all 512 two-name families of normalized non-tautological clauses, all nonempty row sets for each bit at $J=1,2$, and the forced middle layers and allowed clauses at $v=5,7,9$. It does not enumerate arbitrary large DAGs or decide the general case $J=1$ at width $v-2$.

[matching]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Statements.lean#L18-L26
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/LowerBound.lean#L37-L61
[simple]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/SimplerQuestions.lean#L20-L26
[explicit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/ExplicitFunction.lean#L139-L146
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/consequences.tex#L39-L46
[construction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/LiftingTheorem.lean#L120-L140
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Statements.lean#L93-L104
[width]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Resolution/Width.lean#L139-L151
[cnf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CNF.lean#L9-L27
[rules]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Resolution.lean#L11-L19
[deriv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Derivation.lean#L10-L15
[complete]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Resolution/Basic.lean#L72-L79
[solution]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Sanity/Lifting.lean#L22-L32
[gadget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Definitions.lean#L139-L161
[strategy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Consistency.lean#L11-L24
