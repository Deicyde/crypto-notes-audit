# Note 184. A rejection bound for every shared proof table

**For any single table, at least one of the two verifiers rejects more than 6.2499985% of the time.** This holds even if the table was chosen as a compromise and neither verifier considers it a good proof. Their two rejection probabilities sum to more than 12.499997%. If one rejection probability is at most $2^{-52}$, the other alone exceeds 12.499997%.

This strengthens [finding 111](../../v1-audit/184/Shared.md). The original comparison starts from a table passing one verifier with high probability. Here we use only the three consistency tests and the two different vanishing equations. The symbols may be arbitrary and the decoded functions need no degree bound. The [six-constraint example](../common184/README.md) gives a small illustration of where the equations disagree.

## Exactly which verifiers?

Use the [same alignment](../../v1-audit/184/Shared.md#compare-identical-spaces) throughout. Take an ordinary acyclic NAND circuit without constant sources. Give the input and gate wires the same distinct names in both constructions. Use the [appendix choice of vectors](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/curve.tex#L4-L10) with the [formal space and naming](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Construction.lean#L56-L84), and the same coordinates, basis and certificate shift. Write $b,c$ for the formal zero and one wires, unused as circuit wires in the text, $o$ for the output wire and $p\ne o$ for the auxiliary name in the printed output test. Either $p=b$ or $p=c$ is allowed. Use the uniform constraint lists before sampling with fair coins.

Let $r_P,r_L$ denote the two rejection probabilities and let $q=\ell^2$, $\ell=2^j$, $j\ge23$. We prove

$$
8(r_P+r_L)\ \ge\ 1-\delta,\qquad
\delta=\frac{2\ell+13}{q}.
$$

For a satisfiable circuit, an honest proof for either construction passes all seven shared tests in both. Thus the minimum of the sum is between $(1-\delta)/8$ and $1/8$. The bound on the sum is close to best possible. We make no claim about whether the two risks can be balanced equally.

The [printed Theorem 8.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L9-L18) and [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Statements.lean#L28-L41) require a suitable table for each satisfiable circuit in the chosen system. Both survive. With a common numbering and alphabet, the [table conversion for Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Class/Gap.lean#L26-L67) preserves these probabilities exactly. The [fair-coin conversion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Class/Repetition.lean#L74-L115) can reduce rejection by a factor of at most two in one round. Our displayed numbers apply directly to the list law. The [companion reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/PCP.lean#L22-L43) uses a single system, so the difference between two witnesses creates no gap in its hypothesis.

## Reducing to three arbitrary functions

Couple the two [vanishing checks](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Tests.lean#L95-L106) at the same uniform place $((X,Y,Z),v)$. Here $X,Y,Z$ are independent uniform blocks in the space $V$. Both checks compare their left side with exactly the same difference of fourth coordinates. If both pass, their left sides agree.

For each of the first three coordinates independently draw a fresh uniform place, replacing its first block by $X,Y,Z$ respectively. Read coordinate one at each resulting place. These are precisely the comparisons made by the [formal consistency tests](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Tests.lean#L26-L39) and [their printed counterparts](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L38-L51). Fix the three fresh places before replacing their first blocks. The three readings are now arbitrary, possibly different functions $a(X),d(Y),h(Z)$. The initial blocks remain independent and uniform.

We show that the two left sides on these readings agree with probability at most $\delta$ for every such triple of functions. Average over the fresh places. Except on this agreement event, one of the three consistency comparisons or one of the two vanishing tests must have failed. Adding their five failure probabilities gives at least $1-\delta$. Each vanishing branch has weight $1/8$ and each shared consistency branch occurs in both verifiers, proving the bound. The same argument bounds the second verifier's rejection after subtracting the first verifier's rejection. At the smallest field, $\delta\le 16777229/70368744177664<2^{-22}+2^{-42}$. This gives the strict numerical bounds above, including after subtracting $2^{-52}$.

## The two equations at a fixed third block

Write $L_u$ for the [extension by principal minors](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/minors.tex#L34-L60) of the indicator of corner $u$. It equals one at its own corner and zero at all other corners. Triple indicators factor by the block diagonal determinant. Each $L_u$ has degree at most one along all block directions. By the [distance lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/lowdegree.tex#L5-L16) a nonzero function of degree at most $m$ along those directions vanishes with probability at most $2m/q$. We use this only for $m=1,2$ and only on functions of the coefficients. See also the [formal distance proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Tests/Distance.lean#L18-L44).

Discard $Z$ with $L_b(Z)L_c(Z)=0$, costing at most $4/q$. Fix any remaining $Z$, put $h=h(Z)$ and abbreviate $W_u=L_u(X)L_u(Y)L_u(Z)$. Let $I$ be all corner names except input wires, and $J=I\setminus\{b,c\}$. The [printed rows](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L22-L36), [formal rows](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Equations.lean#L41-L72) and [coefficient extension](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Identity.lean#L65-L84) give

$$
\begin{aligned}
\alpha(X,Y)&=\sum_{u\in I} W_u,\\
\lambda(X,Y)&=L_o(X)L_b(Y)L_c(Z),\\
F(X,Y)&=h\sum_{u\in J} W_u+ W_c+\lambda(X,Y)
     +(h+1)L_o(X)L_p(Y)L_o(Z).
\end{aligned}
$$

The NAND rows and the input bit rows cancel. The two remaining constant-wire rows cancel the linear terms at $b,c$, leaving a constant at $c$. The formal output row contributes $\lambda(a(X)+1)$, the printed one contributes the last term in $F$. All arithmetic is in characteristic two. Thus agreement is exactly

$$
P_X(Y)d(Y)=Q_X(Y),\quad
P_X(Y)=a(X)\alpha(X,Y),\quad
Q_X(Y)=a(X)\lambda(X,Y)+F(X,Y).
$$

For fixed $X$ these two functions of $Y$ have degree at most one along every direction. The value $a(X)$ is just a scalar. For the other axis we will eliminate it before using the distance lemma.

## Bounding how many rows can give the same equation

At $Y=c$ put

$$
U(X)=\alpha(X,c)=L_c(X)L_c(Z),\qquad
V_0(X)=F(X,c)=U(X)+K L_o(X),\quad
K=\mathbf 1_{p=c}(h+1)L_o(Z).
$$

Here $\lambda(X,c)=0$. Retain rows with $U(X)$, $\alpha(X,b)=L_b(X)L_b(Z)$ and $V_0(X)$ all nonzero. We lose at most $6/q$ of the rows. Each of the three functions has degree at most one and is nonzero at its corresponding corner $c,b,c$.

For two retained rows $s,X$ with $a(s),a(X)\ne0$, call them related when

$$
P_X(Y)Q_s(Y)=Q_X(Y)P_s(Y)\qquad\text{for every }Y.
$$

All other pairs are unrelated. No division at a zero of either row function is involved. We claim that for each $s$, at most $4/q$ of all rows are related to it.

Fix a retained $s$ with $a(s)\ne0$. Then $P_s(b),P_s(c),Q_s(c)$ are nonzero. Substitution at $c$ forces $a(X)=R(X)/S(X)$ on related rows, with $R=P_s(c)V_0$ and $S=Q_s(c)U$. Hence each such row satisfies, for every $Y$,

$$
R(X)\alpha(X,Y)Q_s(Y)=
\big(\lambda(X,Y)R(X)+F(X,Y)S(X)\big)P_s(Y).
$$

* If $K\ne0$, take $Y=b$. The identity fails at $X=o$. Indeed $\alpha(o,b)=U(o)=0$, whereas $\lambda(o,b)=L_c(Z)$, $R(o)=P_s(c)K$ and $P_s(b)$ are nonzero. The equality has degree at most two in $X$ after clearing denominators, proving the claim. This test point need not itself be a retained row.
* If $K=0$, cancel $U$ on the retained rows first, so $R=P_s(c)$ and $S=Q_s(c)$ are nonzero constants. Choose a column $Y$ where $P_s(Y),L_b(Y),L_c(Y)$ are all nonzero. Such a column exists by the distance lemma since $P_s(c)\ne0$. At $X=b$ we have $F=\lambda=0$ and $\alpha\ne0$, forcing $Q_s(Y)=0$. At $X=c$ we have $F=\alpha\ne0$ and $\lambda=0$, making that impossible. At least one evaluation fails. The degree in $X$ is now at most one.

This proves the claim. For unrelated rows the fraction of columns on which both succeed is at most $4/q$. Discarded rows count as having no successes. A retained row with $a(X)=0$ can succeed only where $Q_X=0$, and $Q_X(c)\ne0$. For the remaining unrelated pairs the cross product equality is necessary at each common success and fails somewhere by definition. Its degree in $Y$ is at most two.

## Counting the agreements

Let $e$ be the probability of agreement on a retained row, with discarded rows still in the denominator. Pick two independent rows and a common column. By averaging the square of the column success fraction, both rows succeed with probability at least $e^2$. The unrelated pairs contribute at most $4/q$. For related pairs first require the first row to succeed. Independently the second row is related to that row with probability at most $4/q$. Their contribution is at most $4e/q$.

Consequently $qe^2\le4+4e$, giving $qe\le 2\ell+3$ by substitution into the quadratic. Adding back the discarded rows and third blocks gives the claimed $(2\ell+13)/q$ for arbitrary $a,d,h$. No step assumes these functions agree or interpolate to polynomials.

## Reproduction and limits

Run `sh audit-dec27/robust184/replay.sh` from the audit root with Elan, Lean 4.34.1 and Python 3.10 or later. It builds four files in an empty directory, treats warnings as errors and compares 21 [dependency reports](expected.log).

* [Ratios.lean](Ratios.lean) proves the row separation over a field, with the corner identities explicit. [Incidence.lean](Incidence.lean) proves the finite counting inequality for arbitrary lists and row relations.
* [Combined.lean](Combined.lean) combines both arguments for a fixed third block. Its `Distance` hypotheses are the indicated small zero sets and existence of a common nonzero column. [Bounds.lean](Bounds.lean) proves the quadratic estimate, accounting for the dropped fractions, the pointwise union bound and the numerical thresholds.
* [check.py](check.py) compares separately evaluated equations with the coefficient formula on 110,592 small-field cases and checks all three-by-three incidence patterns at three counting thresholds. The [finite log](expected-python.log) includes the exact large-field arithmetic. The four-element field tests the algebra alone.

The Lean replay uses Std and explicit hypotheses. The derivation of the slice and its distance hypotheses from the pinned construction, the sampling argument and the final application to the verifiers are written proofs. The checks do not recompile the full PCP development.
