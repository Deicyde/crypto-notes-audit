# Findings 55 and 62 · How many solutions do the extra sheets add?

**At the degree used by Note 195, none.** Every solution on the combined cover is copied from the congruence cover. This holds at every finite level, including the field of 81 elements left open in the [earlier calculation](https://github.com/Deicyde/crypto-notes-audit/blob/99c419058fef5b22b5406e0121bbfbfd27107989/grid-covers/Exact.md). The extra sheets increase the denominator by exactly their number. This strengthens the [bounds used by the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L118-L125).

More precisely, let $N_m$ be the congruence kernel, $K_j$ the trace kernel at level $j$, $t_j=[H:H\cap K_j]$ and $\nu$ the dimension of the solution space divided by the number of sheets. Over the construction field, for all the paper's parameters and $m\ge2,\ j\ge0$,
$$
[H:N_m\cap K_j]=[H:N_m]\,t_j,\qquad
\nu(N_m\cap K_j)=\nu(N_m)/t_j.
$$
If $L=\lim_m\nu(N_m)$, the fixed-$j$ limit is exactly $L/t_j$ and $t_m\nu(N_m\cap K_m)\to L$. This leaves the value of $L$ open.

## Where the conclusion changes

Raise the allowed polynomial degree on each line, which changes the matrix. For every $j\ge3$ the first extra solution appears at exactly the following degrees.

| Field | Paper's degree | $m=2$ | $m=3$ | $m\ge4$ |
|---|---:|---:|---:|---:|
| 64 elements | 16 | 32 | 28 | 24 |
| 81 elements | 18 | 27 | 24 | 21 |
| General $q=h^2$ | $2h$ | $q/p$ | $(q-h)/p$ | $(q-2h)/p$ |

There is a second question. Do the additional solutions remain visible after dividing by the increasing number of sheets? For the 64-element field along the diagonal $j=m$, the normalized dimension tends to zero through degree 31. At degree 32 it tends to 128. Thus extra solutions can persist at **every** sufficiently deep finite level and still disappear after normalization.

## Proofs and checks

| Report | What it establishes |
|---|---|
| [Uniform](Uniform.md) | The index identity, the proof that all solutions descend below the threshold and the last parameter case of the earlier calculation. |
| [Sharp](Sharp.md) | Explicit solutions that vary across the extra sheets at the first possible degree, with a second proof at the two lowest levels. |
| [Duality](Duality.md) | A second sharp threshold for high degrees, the diagonal limit for every degree in characteristic two and a formula reducing the base-level count to a smaller problem. |
| [All degree pairs](AllCaps.md) | A closed formula for that smaller problem at $j=3$, completing the count for every degree at $m=2,j=3$ in every characteristic. |
| [First layer](FirstLayer.md) | Independent low-degree derivations on the third trace quotient. |
| [The 81-element case](Trace81.md) | The original calculation in detail, including how to define the test function on the axes. |

The results are written mathematical arguments with finite checks. They do not amend the upstream Lean theorem. The conclusions concern the specified congruence and trace chains. The [separate interval construction](https://github.com/Deicyde/crypto-notes-audit/blob/99c419058fef5b22b5406e0121bbfbfd27107989/grid-covers/Towers.md) permits composites that are irregular over the original base.

## Reproduction

Run **bash check.sh** from this directory with Python 3.10 or later, using the standard library. The script checks file hashes, runs six checks with assertions enabled and compares each complete output against its expected log. The two field examples include exhaustive line checks of the degree obstruction at $m=3$. At $m=2,j=3$ the elimination check covers all 145 degree caps across the two fields. These finite replays do not establish the statements at all levels.
