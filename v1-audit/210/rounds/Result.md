# Note 210 · Does the change from repeated corrections to a single minimum matter?

**Theorem 1.3 survives.** We checked the [formal statement][statement] twice in Lean, once with the project's [global minimum][minimum] and once with [finite iteration as in the paper][paper]. Both proofs give the same bound for maps into rectangular matrices over every prime field. Their witnesses need not be the closest linear maps to the original input.

## An actual tie

On the field with five elements, take scalar outputs $f=(0,2,0,0,0)$ in order from zero to four. The [first transformation][odd] takes the odd part $(0,1,0,0,-1)$. Now two linear maps tie for the best score. Each misses two of the five transformed values.

| Linear map | Mistakes against the original input | Mistakes against the odd part |
|---|---:|---:|
| Always zero | 1 | 2 |
| Identity | 4 | 2 |

This factor of four is [the largest possible for this choice of odd part](Iteration.md). Both outputs satisfy the theorem. It compares the mean error with the mean rank of the failure of additivity, here $10/25$. The [next theorem][next] uses just that bound when it fits a map on a subspace. No step there requires the closest possible fit.

## Why the rounds stop

Let $r(f)$ be the mean rank of $f(a)-f(b)-f(a-b)$ and $d(f,g)$ the mean rank of the difference. The sum $m(f)=|G|^2r(f)$ is an integer. In [Rounds.lean](Rounds.lean) every sequence of steps satisfying the two printed bounds obeys

$$
2^k m(f_{3k})\le m(f_0),\qquad
d(f_0,f_j)+4{,}000{,}000\,r(f_j)\le4{,}000{,}000\,r(f_0).
$$

Three rounds more than halve the defect. As soon as $2^k>m(f_0)$ the output is additive, hence linear over the prime field. This also covers zero initial defect. There is no limit of maps to justify. The initial passage to an odd map costs at most $2r(f)$ and at most doubles the defect. The coefficient is therefore at most $8{,}000{,}002$, below the stated $10^7$.

The same integer argument handles an equality case. At weight $4{,}000{,}000$ the objective is only guaranteed to be nonincreasing. A last step from positive defect to zero would strictly improve it. The Lean proof `tiedMinimum` works back from termination to exclude every positive-defect minimizer. The project uses $4{,}500{,}000$, where the improvement is strict in every positive-defect round.

## Checks inside a round

* [Opposite inputs](Symmetry.md) can have incompatible minimizing choices. On the same five-point odd map, 625 block choices minimize, of which 25 respect negation. An unpaired choice breaks the triple identity before projection. The proof pairs the choices and handles characteristic two separately.
* [The two sides of the matrix](Glue.md) require different arguments. On a diagonal example, reusing the left arguments on the right gives **twice** the permitted mean error. The actual reflected arguments give $1/65{,}536$ of the allowance. The check includes repeated inputs and explains why Lean's smaller loss subspace suffices.
* We reran the [one-round proof][round] with its final bounds tightened to $43/60$ of the defect remaining and $871{,}260$ times the defect in movement. The proof body is unchanged. The termination and equality proofs use only the published $3/4$ and $10^6$.

## Reproduction and limits

From this directory run `sh replay.sh /path/to/crypto-notes` with Lean 4.34.1, Python 3.10 or later, and an absolute `LEAN_PATH` for the pinned Shared and Mathlib builds. The [collector](collect.py) reads revision `a9d52cd52f439085d5bcb306a8c318cd258878e9`. It combines ten complete Lean module bodies and the two [original exports][main] with the audit proofs. We reused compiled dependencies.

The [trace](Trace.lean) follows selected declarations through proof bodies in the GowersFour namespace. The [log](Full.log) distinguishes the two routes for the average, worst-case and coordinate-free conclusions. Both routes use the same one-round argument. The iterative proofs do not use the project's final minimization. All 36 axiom reports contain only standard axioms. The [replay](replay.sh) also compares the three Python transcripts.

The factor-four comparison and the two example analyses are mathematical arguments with exact finite tests. This pass did not rebuild the later inverse theorem. The [previous check](../../../audit-dec27/rank210/README.md) concerns the minimum positive defect and pointwise errors. This comparison adds no numbered finding.

[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Statements.lean#L35-L47
[minimum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest.lean#L56-L79
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/test.tex#L163-L187
[odd]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest.lean#L26-L54
[next]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/FreimanRuzsa.lean#L117-L136
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest/Correction.lean#L181-L209
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Main.lean#L15-L19
