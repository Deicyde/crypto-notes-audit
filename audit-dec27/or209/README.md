# Note 209 · The same winning guess works across the lifetime cap

**Findings 59 and 60 leave Theorems 5.1 and 1.2 intact.** The two experiments can disagree on a round's classification and on the maximum growth factor. Even so, on at least 90% of the original $m$ rounds, either the degree alone proves the required support bound or the same winning guess passes the paper's stricter degree tests under both experiments. For that guess, the growth factors have **exactly the same product**. This holds for every assignment of lifetimes and every permitted polynomial.

This strengthens the [earlier comparison](../../findings-59-61/Prefix.md) by keeping all $m$ scales, the same polynomial and the original cutoff. It also explains why the [forced example](../../v1-audit/209/Forced.md) can change both intermediate quantities without spoiling the main bound.

## Which rounds can we keep?

Fix the hypotheses of [Theorem 5.1][paper5]. Multilinearize the polynomial as [the paper specifies][facts]. Write $d$ for the degree bound, $Q$ for the polynomial left in round $j$, and $h=m-j$. Couple the two experiments by replacing each sampled lifetime $\lambda_i$ with $\min(\lambda_i,m)$. The same variables survive to $j$ in both, so $Q$ is identical. Use the [paper's uncapped score][paperScore] $\Phi_j$, the maximum of $|S|+r_j(S)$ over surviving monomials.

Discard a round only if $\deg Q\ge\kappa$ and at least one of these holds.

* The original round is bad, meaning that no highest-scoring monomial satisfies $|S|<r_j(S)+\kappa$.
* Some surviving monomial has $r_j(S)>\kappa h$. These are exactly the monomials whose durability changes. The [defining minimum][score] keeps every term through $c=h$ in paper numbering. All later costs are at least $\kappa h$, and after capping the term at $c=h+1$ is exactly $\kappa h$.

Use the potential

$$
V_j=\min\{\Phi_j,\kappa(m-j)\}.
$$

It is nonincreasing. On an original bad round both arguments decrease by at least $\kappa$, by [the score recurrence][scoreDrop]. On a round with changed durability and $h\ge1$, the affected monomial has size at least its durability. Thus $\Phi_j>2\kappa h\ge\kappa(h+1)$. When $h=0$ the discard rule itself requires $\Phi_j\ge\deg Q\ge\kappa$. In either case $\Phi_{j-1}\ge\kappa(h+1)$, so $V_{j-1}-V_j\ge\kappa$.

The number discarded is at most $V_0/\kappa\le2d/\kappa\le m/10$. This counts bad rounds and changed durabilities together. It never subtracts a separate allowance for the cap.

## Why the products agree

For a retained round with $\deg Q<\kappa$, the [cube support bound][facts] gives $\mu(\operatorname{supp}Q)\ge2^{1-\kappa}$ immediately. Otherwise, every monomial has the same score in both experiments. Choose any good winning monomial $S$ and let $D=r_j(S)\le\kappa h$. We have $\deg Q\le\Phi_j<2D+\kappa$, which forces $h\ge1$.

Write $U_c$ for the original variables surviving to $j+c$, $R_b=U_b\setminus U_{b+1}$ and $A=\operatorname{supp}Q$. Write $A^U$ for the points that can reach $A$ by changing only coordinates in $U$. For this one $D$, use the [derivative unions][unions] $B_b(D)$ and the ratios

$$
g_b(D)=\frac{\mu(B_b(D)^{R_b})}{\mu(B_b(D))}.
$$

The [paper's winning-guess argument][paperWinner] and the [Lean derivative bound][leanWinner] apply because $S$ wins and qualifies on both sides. Each eligible derivative has degree below $2\kappa b+\kappa$, hence at most $3\kappa b$ for $b\ge1$. The selected guess falls in the admissible window in both experiments. Lean writes the guess as [the natural number $D-\kappa b$ truncated at zero][shift]. The broader [support test][admit] therefore accepts the union, even if it admits other guesses as well.

**Before the cap**, for $0\le b<h$, the possible derivative sets $W\subseteq U_{b+1}$ are identical. The eligibility inequalities for $c>h$ hold automatically since $\kappa(c-1)\ge D$. Thus $B_b(D)$ agrees, and $g_b(D)$ agrees for $1\le b<h$.

**At and beyond the cap**, for $b\ge h$ all subsets of $U_{b+1}$ are eligible in the paper. Consequently

$$
B_b(D)=A^{U_{b+1}}.
$$

One inclusion is the [signed-difference support lemma][facts]. For the converse, a nonzero value somewhere on the fiber implies that some mixed derivative, possibly the empty one, is nonzero at the starting point. To see this, free one bit at a time. Either the starting value is already nonzero or a change to a nonzero value gives a nonzero difference. Iterating this observation over the other bits proves the identity. For a multilinear polynomial, evaluating this difference is exactly differentiation in that bit. Taking each free coordinate once therefore generates all the required mixed derivatives. The [Lean check](Common.lean) proves both directions for any list of bit assignments.

Freeing $R_b$ now gives $A^{U_b}$. The original tail is finite up to factors equal to one and telescopes to

$$
\prod_{b\ge h}g_b(D)
=\prod_{b\ge h}\frac{\mu(A^{U_b})}{\mu(A^{U_{b+1}})}
=\frac{\mu(A^{U_h})}{\mu(A)}.
$$

After capping, at $b=h$ only the empty derivative remains and all of $U_h$ is freed. This gives exactly the last displayed ratio, with all later factors one. The equality concerns the chosen guess. Taking the maximum over guesses separately at each step can still produce different products.

## Independent check of the forced example

For $\kappa=2$ and six freed bits the [earlier construction](../../v1-audit/209/Forced.md#attainment-including-the-last-round-change) gives $Q=H+XZ(1+Y)+ZR$ on 15 bits. Its support is $H\lor(Z\land(X\lor R))$. The four blocks for $X,Z,R,H$ have $4,2,64,64$ assignments respectively and one satisfying assignment each. The factor $1+Y$ is positive.

The support has $4\cdot2\cdot64+63(4+64-1)=4733$ points. Freeing the $X$ bits gives $H\lor Z$, with $4\cdot2\cdot64+63\cdot4\cdot64=16640$ points. At $j=m-2$ the winner uses $D=4$. Its first union is $Z=1$ and its first factor is one. The common product is therefore $16640/4733$. Lean can also admit the union $H\lor Z$ at a lower guess, so its first maximum is $32768/16640=128/65$. At $j=m$ the surviving $X$ monomial loses durability and that round is discarded. The two effects both survive this check.

## Consequence for the stated theorems

Choose a winning guess deterministically when there are ties. Let $Y$ be the log of the common product on retained high-degree rounds and zero elsewhere. It is nonnegative and bounded pointwise by the [formal total loss][loss] on the capped draw. This comparison also holds against the [paper's total loss][paperLoss] on the original draw. The retained event can depend on all lifetimes. We only use the **unconditional** bound $\mathbb E Y\le0.34\kappa$. The initial derivative union has measure at least $2^{1-\kappa}$, and the [successive inclusions][unions] give $\mu(A)\ge2^{1-\kappa}e^{-Y}$ on retained rounds. This includes the low-degree case.

For uniform independent $j$, the [same averaging argument][average] now gives

$$
\Pr_{\nu_m}[P\ne0]\ge0.9\cdot2^{1-\kappa}\exp(-0.34\kappa/0.9)\ge1.8/3^\kappa.
$$

The [input law][marginal] is unchanged. This proves the real case. To get [Theorem 5.1 in Lean][lean5] over any field of characteristic zero, first use the [support transfer](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Facts.lean#L167-L185) to choose a real representative of no greater degree with the same nonzero set. The [formal proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Main.lean#L56-L57) makes this reduction too. The common guess refers to the two lifetime experiments on that same representative. The [main reduction][mainUse] still contradicts the upper bound $1.75\varepsilon$ when $\varepsilon\le3^{-\kappa}$. The [paper][paper1] and [formal statement][lean1] agree on the characteristic-zero field, both error endpoints, the binary logarithm and the constant $3300$. The [one-scale case and parameter choice][mainParams] need no new hypothesis.

## Reproduction and limits

Run `sh replay.sh` here with Lean 4.34.1 and Python 3.14. [Common.lean](Common.lean) checks the integer potential and count, threshold and index calculations, the full derivative union identity, telescoping after clearing denominators and the 15-bit counts. [Lean log](expected.log) · [Replay script](replay.sh).

[finite.py](finite.py) tests every three-bit Boolean table nonzero at zero, remaining lifetimes from zero through four, $\kappa=1,2$ and $h=1,2,3$. It independently checks the shared guesses, derivative degrees, expansion inclusions and exact products. Of 96,000 local cases, 33,903 have a multi-step tail whose product exceeds one. [Exact output](finite.log).

The checks use Std and abstract the upstream scores and difference operations. The link to the original polynomial definitions, the probability argument and the application to Theorem 1.2 are written deductions. This recheck does not rebuild the upstream Mathlib project or reprove the separate extremal claim about all possible first-step ratios.

[paper5]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L5-L16
[facts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/facts.tex#L5-L26
[paperScore]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L20-L38
[score]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Score.lean#L30-L43
[scoreDrop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Score.lean#L94-L114
[unions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L42-L59
[paperWinner]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L97-L121
[leanWinner]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/GoodRound.lean#L25-L48
[shift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Unions.lean#L10-L31
[admit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Unions.lean#L67-L77
[loss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Loss.lean#L75-L119
[paperLoss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L65-L93
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds.lean#L48-L77
[marginal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Lifetimes.lean#L92-L102
[lean5]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Statements.lean#L78-L82
[mainUse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L57-L65
[paper1]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L27-L32
[lean1]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Statements.lean#L21-L25
[mainParams]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L110-L131
