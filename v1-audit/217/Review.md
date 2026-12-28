# Note 217 · How much probability can one partner receive?

**Theorem 1.1 survives the check.** On a full cube cover with five distinct planes, sharing each exceptional outcome equally among all eligible partners sends three times the target’s probability to one target. The proof can afford only twice that probability. Both [the paper][paper] and [Lean][choice] choose a maximizer and break ties consistently, which avoids the overload. We also recovered the exact $7/2$ bound by a different argument that never breaks ties.

## A failure without repeated planes

Use the zero sets of these five forms on the three-dimensional cube.

$$
1-100x,\quad 1-5x,\quad 3-2x,\quad 1-2y,\quad 1-2z.
$$

Every edge is strictly sliced, and no form vanishes at any vertex. The [paper’s distribution][coins] has cap $A=9$. Fix the $x$ direction. For a positive exponent vector $k$, let $P_k$ be the product of the indicated powers, with $\|P_k\|^2$ the sum of its squares on the cube. Give plane $g$ the score

$$
R_g(k)=|w_{g,x}|\,\frac{\|P_{k-e_g}\|}{\|P_k\|}.
$$

Here $w_{g,x}$ is its coefficient on $x$. A plane is [eligible][bad] if $R_g(k)^2\ge 8$. The exceptional set $B$ consists of vectors with an eligible plane. Its potential partners are the vectors obtained by decreasing one positive exponent by one.

Take $q=(1,1,7,1,1)$. The last two factors have modulus one. Thus, apart from a common factor four, the squared norm at $(a,b,c,1,1)$ is $9^c+99^{2a}4^{2b}$. Substitution gives

| Source | Eligible planes | Unique maximizer | Mass sent to $q$ if shared equally |
|---|---|---|---|
| $q+e_1$ | 1 | 1 | $2\nu(q)$ |
| $q+e_2$ | 1, 2 | 1 | $\nu(q)$ |

Both source probabilities are exactly $2\nu(q)$. The third score is at most two, and the last two scores vanish. Thus these are the only sources capable of sending mass to $q$ by an eligible move. The actual rule sends the second source to $q+e_2-e_1$. This checks the role of **maximization**, separately from the [earlier tie example](Partners.md). The failed rule is a control for the counting argument.

## Independent proof allowing many sources per target

Fix any direction and use the [same nonvanishing reduction][nudge] as the source. The argument works for any [admissible law][law], including dependent exponents. An empty exceptional set needs no argument. Otherwise $m\ge1$. Put $p=128m$. For $k\in B$, normalize the scores by $M=\max_g R_g(k)$ and set $x_g=R_g(k)/M$. Send a fraction

$$
f_g(k)=\frac{x_g^p}{\sum_h x_h^p}
$$

to $k-e_g$. Every positive score receives some share, even below the eligibility threshold.

### Incoming fractions sum to at most one

Fix $q$ and index the positive incoming fractions by $g$, with source $k_g=q+e_g$. For any two such indices $g,h$, both crossed decrements exist, since both source vectors are positive. Their products multiply pointwise to $P_q^2$. [Cauchy–Schwarz][mid] therefore gives

$$
R_h(k_g) R_g(k_h)\ge R_g(k_g)R_h(k_h).
$$

Write $a_{gh}=(R_h(k_g)/R_g(k_g))^p$ and $u_g=f_g(k_g)$. We have $a_{gh}a_{hg}\ge1$ and $u_g\sum_h a_{gh}\le1$, since the sum here may omit some terms of the full denominator. Hence

$$
2u_gu_h\le u_g^2 a_{gh}+u_h^2 a_{hg}.
$$

Summing over ordered pairs gives $(\sum_g u_g)^2\le\sum_g u_g$, as required. The [one-step mass inequality][law] now bounds all incoming probability by $2\nu(q)$.

### Outgoing fractions still capture enough influence

Let $I_g$ be the influence of this direction on $P_{k-e_g}$. The [edge estimate][edge] before applying the eligibility threshold gives

$$
M x_g I_g\ge 2 M x_g-4 .
$$

Indeed the absolute inner product of the partner with its bit flip is at most $2\|P_{k-e_g}\|^2/R_g(k)$ for a positive score. For a zero score the displayed inequality holds directly.

For $0\le x\le1$, summing the geometric series gives $p x^{p-1}(1-x)\le1-x^p$. Thus $\sum_g(x_g^{p-1}-x_g^p)\le m/p=1/128$. At least one $x_g=1$, so the sum of the $p$th powers is at least one. Multiply the edge estimate by $x_g^{p-1}$ and sum. This yields

$$
\sum_g f_g(k) I_g\ge 2-\frac4M\frac{129}{128}\ge\frac47,
$$

where $M^2\ge8$. Weight by $\nu(k)$ and use the incoming bound. The result is $\frac47\nu(B)\le 2\mathbb E_\nu I$, exactly [Lemma 3.2][lemma]. Combining this with [Lemma 3.1][sign] still gives $17/2+7/2=12$. The [final multiplication][finish] gives $12\cdot4\cdot64/63<49$, preserving the constants in [both parts of the theorem][claims].

## Checks and limits

[Transport.lean](Transport.lean) verifies the finite inequalities for incoming and outgoing fractions, normalization, and the final weighted sum. Its inputs include the crossed-score inequalities and the single-edge estimate. Their derivation from the cube and the application of the abstract sums to the exponent law are written proofs. The replay used cached Mathlib dependencies with Lean 4.34.1. We did not rebuild the upstream note.

[The integer check](charges.py) verifies the example, the specified partner rule and the new weighted bounds on all 59,049 positive vectors, including 2,511 exceptional ones. It factors out the two independent exponents on $y,z$. Compare [the results](charges.log) and [ten Lean reports](Transport.log). Set SOURCE and AUDIT to absolute paths of the pinned source and audit checkouts.

~~~sh
p="$AUDIT/v1-audit/217"
python3 -I -B "$p/charges.py" | diff -u "$p/charges.log" -
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true "$p/Transport.lean" | diff -u "$p/Transport.log" -
~~~

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L50-L70
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing/SmallSpread.lean#L49-L58
[coins]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L15-L25
[bad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L27-L32
[nudge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L14-L18
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Definitions.lean#L69-L81
[mid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing/SmallSpread.lean#L60-L64
[edge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L55-L61
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing/SmallSpread.lean#L93-L107
[sign]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L34-L46
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/proof.tex#L73-L81
[claims]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Statements.lean#L10-L18
