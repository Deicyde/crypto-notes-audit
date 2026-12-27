# Note 206 · Does the length bound rely on every run stopping?

**No.** [Theorem 1.2][paper] still follows if a decoder can loop forever on some random choices and can reread entries without limit. It needs a common positive probability of returning the correct answer after reading at most $q$ **distinct** positions. Only the successful runs counted toward that probability have to stay within budget.

## The gap we tested

The formal [decoder][decoder] is a decision tree. The query budget applies on every branch, including answers that could never come from any one word. The [upstream pruning lemma][prune] already accommodates repeats on successful paths in a well-founded tree. An arbitrary partial procedure need not have such a tree. For example, it could read position zero indefinitely on one choice of random tape, even though other tapes solve the problem.

[Bound.lean](Bound.lean) models a fixed tape by a rule on the history of answers. It can return a value, request the next position, or fail to produce a next action. The history can also grow forever. Each finite successful run is witnessed by a derivation of $\mathrm{Hit}$. A fresh read consumes one unit and stores its answer. A repeated read consumes none.

The proof reconstructs a tree using only the answers already stored. Replay the rule until it returns or requests a fresh position. Determinism gives at most one such next action. If none exists, return zero. Also return zero if a fresh read would exceed the budget. Otherwise branch on that value and continue. This construction uses classical choice and need not be computable. That is allowed by the formal decoder definition. Induction on the finite success witness shows that every counted output survives. We reuse the original measurable event for each input, so the [uniform probability requirement](README.md) is unchanged.

## What follows quantitatively

The last implication takes [LengthBound][statement] as a hypothesis. For every $q\ge2$ it gives one $c_q>0$ before choosing the field, dimensions, error fraction, map or success probability. With $L=\log_2(\rho k/q)$ the conclusion is

$$
\log_2 n\ \ge\ c_q L^{q/(q-1)}/\log_2 L.
$$

The checked expression uses real division. In particular the exponent for three queries is $3/2$. The [upstream proof][length] derives $n>0$ and $L\ge2$ from decodability and $\rho k\ge4q$. We also checked the extra restriction $10q\le\Delta^{1/4}$ in the walk argument. In the [complementary case][small], $\sqrt\Delta <100q^2\le64q4^qD=b$, so the left side of the [hypergraph inequality][hyper] is at most $1/b<1/\sqrt\Delta$. No range is lost.

## Replay

With SOURCE_ROOT pointing to the pinned checkout and LEAN_PATH containing the matching Mathlib and dependencies, run [the script](replay.sh) with Bash. It builds the definitions and statements in a temporary directory and compares the [axiom report](Bound.log). We checked the transfer in Lean and read the cited analytic steps. We did not recompile the full analytic proof.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/tex/intro.tex#L11-L25
[decoder]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Definitions.lean#L20-L49
[prune]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Sanity.lean#L169-L187
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Statements.lean#L15-L28
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Length.lean#L133-L162
[small]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Hypergraph.lean#L78-L114
[hyper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Statements.lean#L56-L66
