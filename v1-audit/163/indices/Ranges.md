# When does the printed numbering fit?

The [fixed-width source][source] has $m=2^\lambda$ clauses, $\lambda\ge 1$. Read the indices in [Appendix B.1][paper] as the **printed** numbers. The largest is $P+6m$, where $P=B^j$ is the first power strictly above $6m$. The additional clauses use every copy and the shared variable. There are $6m+1$ distinct names and $m+2\cdot 3^2m=19m$ clauses. The [formal ceiling][formal] compares the **largest printed name** with the clause count. Lean stores a printed name $n$ as $n-1$.

For a given $j$, the printed construction exceeds this ceiling exactly when

$$
B^{j-1}\le 6m \quad\text{and}\quad 13m<B^j.
$$

The second inequality already implies $6m<B^j$. Equality at $13m=B^j$ fits, as for $B=26$, $m=2$. This test concerns the formula. A claim about membership of its encoded string also requires ruling out other parses.

## Decimal examples

| $\lambda$ | $m$ | $P$ | Largest printed name | Clauses | Fits |
|---:|---:|---:|---:|---:|:---|
| 1 | 2 | 100 | 112 | 38 | No |
| 2 | 4 | 100 | 124 | 76 | No |
| 3 | 8 | 100 | 148 | 152 | Yes |
| 4 | 16 | 100 | 196 | 304 | Yes |
| 5 | 32 | 1,000 | 1,192 | 608 | No |

For every decimal $j\ge 2$, let $u$ be the least power of two with $6u\ge 10^{j-1}$. Then $30u<10^j\le 60u$. Both $m=u$ and $m=2u$ exceed the ceiling. A third size $m=4u$ does so exactly when $52u<10^j$. Larger powers of two cannot fail at this $j$. The first three-size group is $j=9$, $\lambda=24,25,26$. Thus even ignoring any fixed number of small sizes would leave infinitely many examples.

## All bases

Binary always fits since $P\le 12m$. Every integer base $B\ge 3$ gives infinitely many failures. For $B^{j-1}>6$, take the least power of two $u_j$ with $6u_j\ge B^{j-1}$ and put $r_j=B^j/u_j$. Then $3B<r_j\le 6B$. A failure at $m=u_j$ occurs exactly when $r_j>13$.

* For $B\ge 5$, this holds immediately.
* For $B=4$, the only power of two in $(12,24]$ is $16$.
* For $B=3$, we have $9<r_j\le 18$. The next $u_{j+1}$ is $2u_j$ if $r_j\le 12$ and $4u_j$ otherwise. If $r_j\le 12$, then $r_{j+1}=3r_j/2>13$. If $12<r_j\le 13$, then $9<r_{j+1}=3r_j/4\le 39/4$, so $r_{j+2}>13$. Every three consecutive exponents in this range contain a failure.

[The integer check](ranges.py) compares a direct scan with the interval formula for bases 2 through 64 and $\lambda=1,\dots,4096$. It also constructs the clauses for the first eight sizes in each base. [The transcript](ranges.log) records finite checks. The argument above establishes the infinite families.

The [project README][readme] identifies the variable bound as a strengthening. The [formal construction][blocks] uses more blocks and proves its own bound. These examples do not refute either lower bound.

[source]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/model.tex#L34-L41
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/appendices.tex#L23-L29
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L30-L58
[readme]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/README.md#L46-L49
[blocks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Encodings/DistinctVariables.lean#L69-L83
