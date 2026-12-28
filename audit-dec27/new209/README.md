# Note 209 · Every capped winner supplies a valid paper guess

**Findings 59 and 60 do not weaken Theorems 5.1 or 1.2.** On every good round in Lean before the final one, **each** qualifying winner supplies a guess that passes the paper's stricter tests on the original draw. The product for that guess agrees exactly across the two experiments. This includes rounds with different winners, which the [earlier comparison](../or209/README.md) could discard. In the final round a capped winner already gives the required degree bound without an expansion.

The distinction between an admissible guess and a winning guess matters. We give examples with unique, different winners whose **own** products differ by a factor asymptotic to $2^{\kappa-4}$. These products are also different quantities from the [maxima over all admissible guesses](../../v1-audit/209/Forced.md).

## Transfer on the actual witnesses

Fix the [paper's hypotheses][theorem], a lifetime assignment and a round $1\le j\le m$. Put $h=m-j$, $t=\kappa h$, $U_c=T_{j+c}$ and $R_b=U_b\setminus U_{b+1}$. Couple [Lean's experiment][life] by capping lifetimes at $m$. The surviving polynomial $Q$ is unchanged. Write $r$ for the original [durability][score] and $\hat r$ for the capped version. Then $\hat r(V)=\min(r(V),t)$ since the terms through $c=h$ are unchanged, the term at $c=h+1$ has capped cost $t$, and all original costs from that point on are at least $t$.

Take **any** witness $S$ of [capped goodness][good] and set $D=\hat r(S)$. For every monomial $V$ of $Q$,

$$
|V|+\min(r(V),t)\le |S|+D<2D+\kappa,\qquad D\le t.
$$

We check the paper's [Definition 5.5][admit] on the **uncapped** draw. At step $b$, $B_b(D')$ is the union of supports of mixed derivatives by sets $W\subseteq U_{b+1}$ with $|W\cap U_c|+\kappa(c-1)\ge D'$ for every $c\ge b+1$.

* At step $b\ge0$, [eligibility][chain] of a derivative set $W\subseteq V$ at guess $D'$ implies $|W|,r(V)\ge w=\max(0,D'-\kappa b)$ by [Step 1][step]. Thus $|V|\ge w$ and $\hat r(V)\ge\min(w,t)$.
* At $D'=D$ we have $w\le t$. Consequently $|V|-|W|<2\kappa b+\kappa$. This bounds the [degree of every eligible derivative][derivative] by $3\kappa b$ for $b\ge1$. The union is nonempty because $r(S)\ge D$ and hence $S\cap U_{b+1}$ works. At $b=0$ this gives a nonzero derivative of degree at most $\kappa-1$.
* Apply the first bullet to the largest guess $D'_b$ with nonempty union. Such a monomial $V$ and derivative $W$ exist by [the support criterion][support]. If $w\ge D$, then $\hat r(V)\ge D$, so $w\le|V|<D+\kappa$. If $w<D$, then $w<D+\kappa$ immediately, without a further bound on $|V|$. Therefore $D'_b<D+\kappa(b+1)\le D+2\kappa b$ for $b\ge1$. This is the original window, even when its upper endpoint moves. The maximum is nonnegative because the empty derivative is available at zero.

This proves admissibility at the actual capped winner's parameter, without assuming the monomial wins before capping. The capped version passes the same derivative test by [Lean's own proof][leanstep], which uses the nonnegative shift $D-\kappa b$.

Let $A=\operatorname{supp}Q$ and use $A^U$ for the cylinder obtained by freeing the coordinates in $U$. The factor at step $b$ is the ratio of the measure of $B_b(D)^{R_b}$ to that of $B_b(D)$. For $b<h$ both eligibility and the freed set agree, because $D\le t$ makes all constraints past the cap automatic. For $b\ge h$ every subset of $U_{b+1}$ qualifies on the original draw. The [mixed-difference identity](../or209/Common.lean) gives $B_b(D)=A^{U_{b+1}}$. The factors from $h$ onward therefore telescope to $\mu(A^{U_h})/\mu(A)$, exactly the single capped factor at $h$ when $h\ge1$.

At $h=0$ the displayed score inequality gives $\deg Q<\kappa$. Product equality can fail. For $\kappa=2,m=10$, take $P=1-x$ and lifetime $m+1$. Both rounds at $j=m$ are good. The capped guess zero gives product one after capping and two before capping.

## Reaching both numbered conclusions

Select a qualifying capped winner with a deterministic tie rule. Let $Y$ be the logarithm of its product on capped-good rounds with $h\ge1$, zero elsewhere. This variable is nonnegative and bounded pointwise by **both** the [formal total loss][loss] and the [paper's total loss][admit] on their coupled draws. We never condition a growth estimate on the winner. The [formal count and expectation][average] give $\Pr(G)\ge0.9$ for capped goodness and $\mathbb E Y\le0.34\kappa$. On $G$ the [support chain][paperend] starting with the derivative above gives $\mu(A)\ge2^{1-\kappa}e^{-Y}$, also valid at $h=0$ by the degree bound. The same averaging argument yields

$$
\Pr_{\nu_m}[P\ne0]\ge0.9\cdot 2^{1-\kappa}\exp(-0.34\kappa/0.9)\ge1.8/3^\kappa.
$$

There is a precise way to align the input witnesses to [Lemma 6.1][paper6] and [its support formulation][lean6]. Multilinearize over any field of characteristic zero. A **single rational coefficient vector** can preserve the zero and one tests of **every subsum** of its coefficients. For every subsum $s$, collect the nonzero elements among $s,s-1$, together with $1$. Choose a rational-linear functional nonzero on this finite list by avoidance of finitely many proper hyperplanes in the dual, and divide by its value at $1$. This is independent of all lifetime draws. By the [coefficient formulas][formulas], every restricted mixed derivative at a cube point is a subsum. The singletons preserve the monomial set. Thus the rational choice preserves every round's scores, derivative degrees, derivative supports and unions, including the input's value one at the origin when required. This proves existence of an aligned choice. The [upstream transfer][real] only needs the input support and does not require arbitrary real representatives to preserve all this data.

This proves the [characteristic-zero version of Theorem 5.1][lean5]. The [many-scale reduction][many] for [Theorem 1.2][theorem1] would give probability at most $1.75\varepsilon$ with $\varepsilon\le3^{-\kappa}$, a contradiction. The [remaining parameter choices][params], one-scale branch and constant $1/3300$ are unchanged.

## How far can the winners separate?

Fix $\kappa\ge5$, $m=140$, $j=m-1$. Let $A,B$ now denote indicators that two disjoint blocks of $a=2\kappa-1$ and $b=2\kappa-2$ bits are all zero. Each is a product of complemented bits. Take $Q=A+B$. All first-block bits have lifetime $m$. Of the second block, $\kappa+2$ bits have lifetime $m+1$ and $r=\kappa-4$ bits expire at $j$. Every proper submonomial scores strictly below its full block.

| Monomial | Capped durability | Capped score | Original durability | Original score |
|---|---|---|---|---|
| First block | $\kappa$ | $3\kappa-1$ | $\kappa$ | $3\kappa-1$ |
| Second block | $\kappa$ | $3\kappa-2$ | $\kappa+2$ | $3\kappa$ |

Both winners qualify. Write $p=2^{-a}+2^{-b}-2^{-a-b}$ for the support density. The transferred guess $\kappa$ has product $1/p$ in both experiments because freeing all first-block bits fills the cube. For the original winner's guess $\kappa+2$, the first step requires differentiation in at least two of the long-lived second-block bits. Their union requires just that the $r$ remaining second-block bits vanish. Freeing the first block has no effect. At step two only the empty derivative remains. Freeing the long-lived bits gives density $v=2^{-a}+2^{-r}-2^{-a-r}$. Thus this winner has product $v/p$. The ratio $1/v$ is asymptotic to $2^{\kappa-4}$.

For $\kappa=5$ the exact products are $131072/767$ and $65664/767$. The guess used on the capped draw remains admissible on the original one, even though its monomial loses the original score comparison.

Here even the **products of stepwise maxima agree**, both equaling $1/p$. All derivatives have degree at most $2\kappa-1$, so the two degree tests agree at every expansion. Before capping, the largest nonempty guess at step one is $2\kappa$. Guesses at most $\kappa$ give factor $1/v$ by including the empty derivative. Larger guesses in the window give factor one, since only the long-lived second-block bits can be differentiated and their full derivative qualifies. At step two the factor is $v/p$ for every admissible guess. After capping only step one can change the set and its factor is $1/p$. Thus looking at the maxima alone would miss the change of witnesses.

### Forcing the comparison for every permitted representative

Put $L=\kappa m/20=7\kappa$. Add two private blocks of $L$ auxiliary bits with lifetime zero, let $J_i$ be their ORs, and use $P=(Q-J_1-J_2)/2$. It has degree $L$ and $P(0)=1$. For any degree-at-most-$L$ representative $F$ with this support, the [signed-block identity](../../v1-audit/209/Forced.md#why-no-choice-of-representative-avoids-this-example) gives

$$
0=F(z,0,0)+\sum_{i\text{ active}}c_i
$$

when exactly $Q(z)$ blocks are active. Indeed, summing over nonempty subsets with sign $(-1)^{|S|-1}$ cancels every proper nonempty monomial of an active block. A full-block coefficient is independent of $z$ by the degree limit. At a fixed $z$ with $Q(z)=1$, activating either block separately gives $c_1=c_2$. At the origin both must be active, so $c_i=-F(0)/2$. Hence $F(z,0,0)=F(0)Q(z)/2$ everywhere. This forces the same products and winners.

As in the [previous parameter check](../../v1-audit/209/Forced.md#main-proof-parameters-and-impact), use $\varepsilon=3^{-\kappa}$ and pad with unused bits to $n=8\kappa\,2^{24m}$. Both proofs can choose this $m,\kappa$. The prescribed draw has positive probability. The support is far too frequent to contradict the lower bound. Under any input scale all $18\kappa-3$ used bits vanish with probability at least $(1-18\cdot2^{-25})^\kappa>1.75\cdot3^{-\kappa}$.

## Replay and limits

[Witness.lean](Witness.lean) checks the capped durability identity, the exact goodness witness, membership, degree and moving-window inequalities, the candidate families before and after the cut, rational projection, coefficient and example arithmetic. [source.py](source.py) verifies the six marked excerpts against the pinned files. The [finite calculation](check.py) reconstructs multilinear coefficients and mixed differences from the full 17-bit table. It checks candidate eligibility, derivative degrees, expansion inclusions, winner-specific products and products of maxima, plus the one-bit final-round exception. See the [Lean log](expected.log) and [finite log](check.log).

The link between the monomial tests and the actual derivative polynomials, the telescoping argument using the previous identity, the field interpretation, the forcing family and the probability deduction are written proofs. This replay does not rebuild the upstream project. Run `sh replay.sh /path/to/crypto-notes` here with Lean 4.34.1, Python 3.10+ and the pinned Mathlib dependencies on `LEAN_PATH`.

[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L5-L16
[life]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Lifetimes.lean#L20-L34
[score]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L20-L37
[good]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Score.lean#L73-L92
[admit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L65-L93
[chain]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L42-L59
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/GoodRound.lean#L18-L23
[derivative]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Facts.lean#L86-L95
[support]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Facts.lean#L113-L128
[leanstep]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/GoodRound.lean#L25-L61
[loss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Loss.lean#L75-L119
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds.lean#L34-L77
[paperend]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L97-L127
[paper6]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/or.tex#L5-L14
[lean6]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L20-L39
[formulas]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Facts.lean#L16-L36
[real]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Facts.lean#L167-L185
[lean5]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Statements.lean#L78-L82
[many]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L57-L65
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L110-L131
[theorem1]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Statements.lean#L21-L25
