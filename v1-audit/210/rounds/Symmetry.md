# Can the block minimizers be chosen independently?

**Odd choices always exist. Arbitrary ties can break the identity in Step 3.** The [paper][step] pairs the choices, and [Lean][choice] implements the same rule. Theorem 1.3 survives this check.

Write $D_f(a,b)=f(a)-f(b)-f(a-b)$. For odd $f$, the change $b\mapsto-b$ preserves the average and negates $D_f$ when $a$ is negated too. The subspaces agree at opposite indices. Thus negation carries every minimizing block at $a$ to one at $-a$. Pick once per two-point orbit. At odd primes the only fixed point is zero, where $f(0)=0$ and $D_f(0,b)=0$, so the zero block minimizes. In characteristic two every point and every block is fixed by negation. Even the constant one is odd over $\mathbb F_2$ despite $D_f(0,b)=1$. [Lean separates these cases][fixed].

## A tie with the paper's own minimizations

Over $\mathbb F_5$ use scalar matrices and $f=(0,1,0,0,-1)$ in residue order. The discrepancy is nonzero exactly at distinct nonzero inputs, so $\rho=12/25$. At $\varepsilon=1/60$ the [first minimization][spaces] on each side has the unique solution $X_0=0$, $X_a=\mathbb F_5$ elsewhere. This costs $1/75$. Omitting any nonzero opposite pair leaves at least two of the 25 ordered pairs uncovered. Adding the origin only costs more. In the second minimization the costs of zero and the full space are $24/25$ and $1/3600$, respectively.

The quotient ranks in Step 2 now vanish. All $5^4=625$ choices with $\xi(0)=0$ minimize, only 25 are odd. Set $\xi(1)=1$ and all other values to zero. For $\psi=f-\xi$ one has $D_\psi(1,0)=0$, while the claimed triple sum $\psi(1)+\psi(0)+\psi(-1)$ is $-1$. This example tests the identity **before** projection. Projection here kills every matrix.

## What remains true without pairing

The one-round rank estimate has an independent proof. Set $(s_1,s_2,s_3)=(a,-b,b-a)$ and let $i,j,k$ be any permutation of the indices. In $D_\psi$ the three corrections are $-\xi(a),\xi(b),\xi(a-b)$ in that order. Modulo the column space indexed by $s_j$ and the row space indexed by $s_k$, the corresponding two corrections vanish by block membership and evenness of the spaces. With $e=1$ for $i=1$ and $e=-1$ otherwise, what remains is

$$
e\big(D_f(e s_i,-e s_j)-\xi(e s_i)\big).
$$

Indeed $D_f$ is the sum of the three values of the original odd map. The pair $(e s_i,-e s_j)$ is uniform, and the two quotient indices in the [Step 2 estimate][step] are $-e s_j,-e s_k$. Thus each ordered quotient rank still averages at most $10\varepsilon\rho$. The same four rank terms and three overlaps give $43\varepsilon\rho$ [after projection][projection]. No oddness of $\xi$ entered this estimate.

But [the next round][round] requires oddness. To see why the bounds on subspaces alone do not guarantee it, use $f(a)I_{125}$, with $\rho=60$. Take every indexed space full and both common spaces spanned by the last 124 coordinates. These choices meet [Lemma 7.3][spaces] directly. The dimension bounds are $125\le60\rho$ and $124\le121\cdot60^2\rho$. The two overlaps are zero and $1=\varepsilon\rho$. These spaces need not minimize the auxiliary objectives. Every block has zero cost. Taking only $\xi(1)=E_{11}$ nonzero leaves a projected map supported at $-1$, with value $-E_{11}$. Its defect is $2/5$, but it is not odd. Taking the opposite block at $-1$ too gives the zero map. [The formal proof][formal] pairs before projecting.

[Exact checks](symmetry.py) and [results](symmetry.log) cover both examples and all six changes of variables, including every scalar correction on the five inputs. The general argument above is mathematical.

[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/test.tex#L136-L147
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest/Correction.lean#L43-L56
[fixed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest/Correction.lean#L125-L150
[spaces]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/test.tex#L47-L68
[projection]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/test.tex#L147-L160
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/test.tex#L165-L175
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest/Correction.lean#L183-L209
