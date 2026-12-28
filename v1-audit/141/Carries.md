# Note 141 · The exact level for equations modulo four

**For linear equations modulo four involving at most $r$ variables each, the least uniform decision level of Algorithm 1 is $r+1$ for every $r\ge3$.** At level $r$ the integer test already decides these instances. The modular test can accept an impossible instance without deleting a single partial solution, even with every prime available. The [earlier example](README.md) changed which partial solutions survived. Here the two algorithms give opposite answers.

This checks the direction of the implication in [Corollary 11.1][cor] and the level hypothesis in [Theorem 1.2][main]. The latter allows a higher level. The [formal theorem][formal] uses an explicit sufficient bound, and its level-three guarantee is for two values. Neither conclusion fails. The smallest example below belongs to Lean's [actual language of ternary equations][equations] with modulus four. The formal [prime-power result][power] also allows a higher level.

## Six variables, four inconsistent constraints

Take the edges of the complete graph on four vertices as variables with values modulo four. The equations are

$$
\begin{aligned}
 x_{12}+x_{13}+x_{14}&=2,\\
-x_{12}+x_{23}+x_{24}&=0,\\
-x_{13}-x_{23}+x_{34}&=0,\\
-x_{14}-x_{24}-x_{34}&=0 .
\end{aligned}
$$

They sum to $0=2$. More generally take the complete graph on $r+1$ vertices and impose outgoing minus incoming sum at every vertex, with the same demands of two at vertex one and zero elsewhere. Orient each edge from its lower endpoint to its higher endpoint. The operation $x-y+z$ preserves all equations and satisfies the [Taylor identities][taylor] since $w(x,x,y)=w(y,x,x)=w(y,y,y)$. All constraints are visible at level $r$.

An integer witness [fixing any target][system] has total mass one on all scopes, by summing down to the empty scope. Replace every variable by the sum of its four possible values weighted by its singleton masses, taken modulo four. On each equation this gives the same result as summing the equation against its joint masses, by marginal consistency. Only satisfying tuples have nonzero mass. Thus these replacements would solve the system. This rules out every integer witness in the first round and works for arbitrary unsolvable linear systems modulo four once all constraints are visible.

## Why all the modular fixing tests pass

Choose **any** initial partial solution on a set $T$ of at most $r$ edges. Some vertex $v$ meets at most one edge of $T$, since the total number of incidences is at most $2r$. First extend the target to an assignment satisfying all equations except the one at $v$.

Indeed, after removing $T$ the graph is connected or has just one isolated vertex and a connected remainder. A cut with at least two vertices on each side needs at least $2(r-1)>r$ edges. An isolated vertex already has its whole equation satisfied by the target and cannot be $v$. In the component of $v$, set the free edges outside a spanning tree to zero and solve from the leaves towards $v$. The remaining error at $v$ is two modulo four.

Pick three edges incident to $v$. In each row below add the indicated shifts to their **signed contributions at $v$**, leaving everything else unchanged. Use these weights in the field of the test.

| Field | Shifts | Weight per row |
| --- | --- | --- |
| Characteristic two | The three permutations of $(0,1,1)$ | $1$ |
| Odd characteristic | The three permutations of $(2,0,0)$ | $1/2$ |
| Odd characteristic | $(2,2,2)$ | $-1/2$ |

Each row corrects the error at $v$. In each field the total weight is one and **each individual shift has the same marginal as a constant zero**. Every other equation, and the chosen target, sees at most one changed coordinate. Its joint weights therefore equal those before the shifts. Taking the marginals of this single weighted table for every scope gives consistency. At level $r$, a scope seeing an entire equation consists of exactly that equation's edges. Hence all forbidden assignments have weight zero, including at $v$.

This verifies [all three conditions][system] on the entire starting family. The [first round][algorithm] deletes nothing and the algorithm accepts. Larger prime limits cannot change the result. Below level $r$ no equation is visible, so those levels also fail.

## Why just one more variable suffices

Suppose an arbitrary system $Ax=b$ modulo four is inconsistent. Some combination of its equations, allowing repetitions, has zero left side and right side two. To see this, sum $i^{y\cdot(Ax-b)}$ over all vectors $x,y$ modulo four, with $i^2=-1$. Summing over $y$ first gives zero. Summing over $x$ first leaves a positive common factor times the sum of $i^{-y\cdot b}$ over $A^{\mathsf{T}}y=0$. As $y=0$ contributes one, some such $y$ has nonzero $y\cdot b$. Double $y$ if that value is odd.

By the [table equivalence][statement] [proved in Lean][proof], any fixing witness modulo two produces an odd number of full rows in which every forbidden assignment on at most $k$ variables occurs evenly often. In each row write the errors in the selected equations as $2b_j+a_j$ with both digits in $\{0,1\}$. The [paper's carry identity][carry] gives

$$
1=\sum_j b_j+\sum_{j<h} a_j a_h\pmod2.
$$

For $k\ge r+1$ the right side sums to zero over the rows. Each $b_j$ vanishes on satisfying tuples. For the product, **expand only the second low bit**. Over the two-element field $a_h$ is a constant plus a linear combination of low bits of individual variables. Each resulting term uses the scope of equation $j$ plus at most one variable, and vanishes whenever equation $j$ holds. Every tuple on which it contributes is therefore forbidden and occurs evenly often. This contradicts the odd row count. The prime two alone rules out every witness, and any genuine solution survives. This proves the upper bound without assuming that integral solvability follows from testing all primes.

## What survives on solvable inputs

In fact the first round at level $r+1$ leaves **exactly the restrictions of genuine solutions**. Fix a target on $T$. If it cannot extend, add one equation per variable of $T$ pinning it to the requested value. The enlarged system is inconsistent. Take a combination giving $0=2$ as before and apply the carry identity to the original fixing table.

The extra equations need care. The table fixes the whole target in the marginal on $T$. This alone need not fix it jointly with an outside variable. Every high bit from a pin, and every low-bit product between two pins, depends only on $T$ and vanishes at the target. Its sum is therefore even. For a mixed product always keep the original equation's low bit intact and take the pin as the second factor. The product uses at most $r+1$ variables and is zero whenever the original equation holds. This supplies the missing cancellation without conditioning on a larger scope. It contradicts the odd row count. Conversely any actual extension supplies a single-row table for every prime and survives all rounds.

## Verification

Run `python3 -B carries.py` with assertions enabled and compare with [the log](carries.log). The [checker](carries.py) exhausts all 4,096 full assignments of the six-variable example, finds a lift by enumeration for all 1,353 targets and checks every marginal for primes 2, 3 and 5. A separate elimination using the marginal equations over the two-element field, with unsupported columns removed, tests whether the empty assignment can have mass one. At level three the normalization row raises the rank from 850 to 851. At level four it leaves the rank at 2,638, forcing mass zero. We also changed the four demands to zero and tested the stronger claim on a solvable instance. Of 2,889 initial targets at level four, exactly 2,313 can be fixed modulo two. This set equals the restrictions of the 64 solutions found by exhaustive search. The elimination expresses each mass as a linear form on free coordinates. Fixing one target requires that its form lie outside the span of all other forms on the same scope. The general graph construction and the reduction to cancellations are written proofs.

A [standalone Lean proof](CarryIdentity.lean) verifies the carry identity for every finite list of errors and the resulting contradiction for any odd table with both cancellations. It takes the cancellation hypotheses as inputs. Run `lean +leanprover/lean4:v4.34.1 CarryIdentity.lean` and compare with [the axiom report](CarryIdentity.log). We did not rebuild the upstream project.

[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/corollaries.tex#L3-L11
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L56-L62
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Statements.lean#L17-L39
[equations]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Examples.lean#L92-L103
[power]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Examples.lean#L157-L166
[taylor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L35-L47
[system]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L65-L81
[algorithm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L85-L102
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Statements.lean#L74-L95
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Main.lean#L75-L91
[carry]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/tables.tex#L40-L48
