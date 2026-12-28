# Note 153 · Can a small active part defeat Proposition 5.3?

**Result.** The exponential dependence of the table length on $1/η$ is necessary, even for minimally unsatisfiable formulas with clauses of width at most three in which every variable matters. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/consequences.tex#L38-L46) and [Lean proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/LiftingTheorem.lean#L120-L140) both choose table lengths above the necessary bounds derived here. No refutation of the lifting theorem or the matching lower bound follows.

## An exact optimum for the stronger formal statement

[Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Statements.lean#L91-L104) drops the restriction to short clauses. Let $m ≤ v ≤ 2^m-1$. Label the internal nodes of a full depth-$m$ binary decision tree with one variable per level. Keep one node per level and give $v-m$ other nodes distinct fresh names. Each leaf contributes the clause falsified exactly by following its path. Every assignment falsifies exactly one clause and every path is feasible, so deleting any clause permits a satisfying assignment. Resolution width is exactly $m$. Every starting clause has $m$ distinct literals and sibling resolution works all the way to the root.

Write $q=4J^2$. For the [actual gadget and rectangle DAG](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Definitions.lean#L139-L161), the minimum node count is exactly $2q^m-1$.

* In a nonempty rectangle on which $X_j ⊕ Y_i$ is constant, let $A,B$ be the sets of row and column indices. Two rows with the same index agree on every table entry in $B$, by comparison with a column of each such index. Symmetrically, the area is at most $|A||B|2^{2J-|A|-|B|} ≤ 2^{2J-2}$, a fraction $1/q$ of all pairs or less since $z/2^z ≤ 1/2$ for positive integers $z$.
* A nonempty leaf rectangle forces every variable on its clause path. Its projection to each of these coordinates is a monochromatic rectangle. Containment in the product of projections bounds its fraction by $q^{-m}$ even with correlations. Reachable leaves cover the domain, so there are at least $q^m$. With $I$ internal nodes and $D$ leaves reachable, the edge count gives $I+D-1 ≤ 2I$ even with sharing.
* Exchange both indices and then both selected bits by binary partitions. This gives a full binary tree with $q$ rectangular leaves per test. Repeat adaptively down each path for exactly $m$ tests.

For $η=1/5,m=5,J=2$, the minimum is 2,097,151. This beats $2^{20}$ but misses $2^{21}$ by one, with the width premise true in both cases. This small $J$ illustrates sensitivity. Taking $m=⌊ηv⌋+1$ for fixed $0<η<1$ and letting $v$ grow gives the necessary condition $\log_2 J ≥ 1/(2η)-1$ for Lean's statement.

## Does requiring short clauses eliminate the obstruction?

Take $α>0$ from [existence of linear-width 3-CNFs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Sanity/Lifting.lean#L143-L160). For $0<η<α$ and large $v$, use $n=⌈ηv/α⌉$ variables. Pass to a minimal unsatisfiable subset, remove repeated literals and retain the $s≤n$ used names. Width still exceeds $ηv$, since every refutation transfers back by [the actual inclusion rules](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Resolution.lean#L11-L19).

Choose a clause $C=A ∨ a$ with literal $a$. Introduce $t=v-s$ fresh names by replacing it with

$$
A ∨ x_1,\quad ¬x_i ∨ x_{i+1}\ (1≤i<t),\quad ¬x_t ∨ a.
$$

Resolving the chain recovers $C$. Conversely, substituting $a$ for all $x_i$ maps any refutation back without increasing width. Swap premise order for negative pivots. Discard tautologies. A tautological premise of a non-tautological conclusion must contain the pivot pair, so the opposite pivot is already in the conclusion and weakening the other premise suffices.

For an omitted old clause set all new bits equal to $a$ in its unique-violation witness. For an omitted chain link take a witness falsifying only $C$, placing the sole drop in $1,x_1,…,x_t,0$ at that link. Thus every clause is essential. Flipping any variable in a uniquely violated clause removes the only previously valid answer.

Query all $s$ old variables. If the chosen false clause is $C$, bisect the sequence above, keeping endpoints 1 and 0 until adjacent. No monotonicity is needed. This takes at most $⌈\log_2(t+1)⌉$ extra tests, hence at most $2q^{n+⌈\log_2(v+1)⌉}-1$ nodes. Comparing with $2^v$ as $v$ grows now forces $\log_2 J ≥ α/(2η)-1$ even in the paper's setting.

[Finite checks](tables.py) reproduce [these results](tables.log) for gadget areas at $J=1,2$, both trees, and a width-four parity formula on the edges of the complete four-vertex graph with eight chain lengths. They check 32,640 assignments of the extended formulas. The asymptotic argument uses the cited existence theorem. No Lean rebuild was performed.
