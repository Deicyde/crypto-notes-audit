# Note 209 · The exact first-step loss survives every choice of polynomial

**The two discrepancies can occur in the same run, even if the proof may choose any polynomial of the allowed degree with the required nonzero set.** We found the largest possible first-step gap in a good round. The same example changes the last round from good to bad when the lifetimes are capped. These effects occur at the parameters of the main proof, including arbitrarily many scales.

The [previous example for finding 59](../../findings-59-61/Support.md) could be avoided by choosing a different representative. The [last-round example for finding 60](../../findings-59-61/Lifetimes.md) fixed a representative but did not force the first discrepancy. Both changes are [disclosed][notes]. **Theorem 1.2 survives.** The proof controls the average under its own rules. The examples below cannot supply the unusually small support the proof seeks.

## The exact maximum

Keep the lifetimes fixed and consider the first expansion inside a [good round][good]. Let $r$ be the number of coordinates freed in this expansion, $s=2^{1-\kappa}$ and $M=2^{\min(r,3\kappa)}$. Let $p$ be the [paper's maximum growth factor][test] and $l$ the [formal maximum][loss]. For every $\kappa\ge 2$ the sharp bound is

$$
1\le \frac{l}{p}\le \frac{1}{s+(1-s)/M}.
$$

For instance, at $\kappa=2$ the largest possible ratio is $128/65$. As $\kappa$ increases the largest ratio approaches $2^{\kappa-1}$ in relative terms. The ratio is one when $r=0$ or $\kappa=1$.

**Why there is an upper bound.** Each [candidate union][unions] collects the points where at least one eligible derivative is nonzero. The paper limits the degree of every derivative. [Lean][admit] asks only that some polynomial of degree at most $3\kappa$ have that union as its nonzero set. The earlier [window comparison](../../findings-59-61/Support.md) accounts for the shift of the integer guesses. The [finite union lemma][facts] gives $l\ge p$.

Use the guess supplied by the winning monomial and call its union $W$. By [Steps 2–4 of Lemma 5.7][winner], it passes the stricter test and its expansion has measure at least $s$. Every larger guess in the window also passes the degree test, since it only removes derivatives. Thus a union $V$ responsible for any increase must contain $W$.

Let $w,v$ be the uniform measures of $W,V$ and $t,c$ those of their expansions. In a fiber obtained by fixing the other coordinates, expansion fills the fiber if it contains even one point. Every newly occupied fiber contains points of $V$ on at least a $1/M$ fraction of its inputs. Indeed, restrict the degree-$3\kappa$ certificate to this fiber and use the [Boolean support bound][facts] and the size of the fiber. Consequently

$$
s\le t\le c\le1,\qquad t\le pw,\qquad v-w\ge(c-t)/M.
$$

Then $Mpv\ge Mt+p(c-t)\ge c+(M-1)t\ge c(1+(M-1)s)$. Taking $l=c/v$ proves the claim. This argument uses the first expansion, where the initial lower bound on $t$ is available.

## Attainment, including the last-round change

Take $m\ge70$, $j=m-2$, $\kappa\ge2$ and $r\ge1$. Put $a=\min(r,3\kappa)$, $h=\min(r,\kappa)$. Use separate groups of variables as follows. Lifetimes are absolute, before capping.

| Symbol | Polynomial | Lifetime |
| --- | --- | --- |
| $X$ | Product of $\kappa$ bits | $m+1$ |
| $Y$ | Product of the first $h$ of the $r$ freed bits | $m-1$ |
| $H$ | Product of one minus each of the first $a$ freed bits | $m-1$ |
| $Z$ | Product of one minus each of $\kappa-1$ bits | $m-2$ |
| $R$ | Product of $2\kappa+2$ bits | $m-2$ |

Only $Y,H$ share bits. For $r>3\kappa$ the extra freed bits are unused. On the remaining cube in round $j$, use

$$
Q=H+XZ(1+Y)+ZR.
$$

It has $Q(0)=1$, values in $\{0,1,2,3\}$ and degree $3\kappa+1$. In either lifetime experiment the monomial using all bits of $X,Y,Z$ has size $2\kappa-1+h$ and [durability][good] $\kappa+h$. It qualifies by one and scores $3\kappa-1+2h$. This beats or ties every other score. Terms of $ZR$ score at most $3\kappa+1$. Terms of $H$ score at most $a+\min(a,\kappa)$, while submonomials of the winning term cannot score more. Ties are allowed.

Only the $X$ bits survive beyond the first expansion. A derivative on a subset of $i$ such bits is eligible up to guess $\kappa+i$, so the window is $1,\ldots,2\kappa$ in the paper's numbering.

* Above $\kappa$, the union is exactly $Z=1$. Every eligible derivative contains the factor $Z$ and the full derivative in $X$ is $Z(1+Y)$. These derivatives all have degree below $3\kappa$. Freeing the $r$ bits leaves the union unchanged.
* At or below $\kappa$ the empty derivative adds $Q$. The union becomes $H=1$ or $Z=1$. The degree of $Q$ disqualifies this guess in the paper, while $H+Z$ certifies it in Lean. This union has density $s+(1-s)/M$ and expands to the whole cube.

Hence $p=1$ and the bound is attained. At all later steps every derivative has degree at most $6\kappa$, so the degree tests agree. The only remaining nontrivial expansion frees the $X$ bits. It acts on the support of $Q$ alone, at step two with capped lives and step three with uncapped lives. Thus even the **whole product** in this example differs by the displayed factor when comparing the two versions. We claim optimality only for the first factor.

At round $m$, the restriction is $1+X$. The full monomial of $X$ wins under both experiments. Its durability is $\kappa$ before the [cap][cap] and zero afterwards. The strict test changes from true to false.

## Why no choice of representative avoids this example

The key detail is the [order of the quantifiers][choose]. The Lean proof chooses a single polynomial of the required degree **before** drawing lifetimes. We can force the desired restriction without requiring uniqueness elsewhere.

Let $D=\lfloor\kappa m/20\rfloor\ge3\kappa+1$. Introduce three disjoint auxiliary blocks of $D$ bits each. Let $A_i$ be one when block $i$ is nonempty and zero otherwise, represented by one minus the product of the complemented bits. Define the initial support using

$$
P=Q-A_1-A_2-A_3.
$$

It has degree $D$ and is nonzero at the origin. Give all auxiliary bits lifetime zero. We show that for **every** polynomial $F$ of degree at most $D$ with the same support, $F(z,0,0,0)=uQ(z)$ for some fixed $u\ne0$. Here $z$ includes any padding outside the three blocks. Multilinearize $F$ first.

This argument works for any function taking values zero through three, with degree at most $D$ and value one at the origin. For fixed $z$ with $Q(z)=b$, activate any $b$ blocks. In each active block take a signed sum over nonempty subsets $S$ of its coordinates, weighting the point with ones on $S$ by $(-1)^{|S|-1}$. Inactive blocks stay zero. The weights in one block sum to one. A monomial involving a proper nonempty subset of that block contributes zero by pairing subsets differing on a free bit. The full monomial contributes $(-1)^{D-1}$. Since the degree is at most $D$, no other variable can occur alongside that full monomial.

Every point in this signed sum is a zero of $P$ and therefore of $F$. We get

$$
0=F(z,0,0,0)+\sum_{i\text{ active}}c_i,
$$

where $c_i$ is the signed full-block coefficient, independent of $z$. Using $z=0$ gives $b=1$ and forces each $c_i=-F(0)$. This proves the assertion with $u=F(0)$. In fact the support requires degree $D$, since all three full-block coefficients must be nonzero. Restricting further at round $m$ preserves the same multiplier. The construction uses a positive-probability event, which can be extremely rare.

## Main-proof parameters and impact

For the unrestricted maximum take $r=3\kappa$, $\varepsilon=3^{-\kappa}$ and pad with unused bits to $n=8\kappa\,2^{24m}$. Write $\ell=\kappa\log_2 3$ and $\theta=2^{-24}$. Both [the paper][params] and [Lean][paramslean] can use these $\kappa,m$. At round $m$ we have $n\theta^m=8\kappa$, above both cutoffs $2(\ell+2)\ln 2$ and $4\ell$. One round later the value falls below both. Unused bits may be assigned lifetime zero. At $m=140$ we have $\log_2(2n/\ell)>3360$, beyond the [elementary range](README.md) in the earlier audit.

This example cannot be the [small support][small] needed for a contradiction. On at least the last half of the scales, each coordinate is one with probability at most $2^{-12m}$. If the first $3\kappa$ freed bits and all auxiliary bits vanish then $P\ge1$. Thus the scale mixture gives the support probability at least

$$
\tfrac12(1-2^{-12m})^{3\kappa+3D}
\ge \tfrac12(0.99)^\kappa > 1.75\cdot3^{-\kappa}.
$$

The middle inequality uses $3\kappa+3D\le m\kappa$ and Bernoulli's inequality. More generally [Lean controls the average loss][avg] under the broader test and [counts good rounds directly][choose] after capping. It does not need the two versions to coincide on each draw. The [independent shorter proof](../../findings-59-61/Prefix.md) also bypasses the disputed combination.

## Reproduction and limits

[Lean](SharpStep.lean) verifies the measure inequality from the fiber bounds, the equality calculation, the scalar coefficient argument and the degree arithmetic at $m=70$. A [second proof](Signed.lean) establishes the signed sum for every monomial on a finite block of arbitrary size. [Python](forced.py) reconstructs the multilinear polynomials, eligible derivatives, growth factors and final flags for $\kappa=2$ and $1\le r\le6$. It checks the signed averages for individual monomials up to block size 14, including the size for $m=140$ at $\kappa=2$. The general proof and its connection to the formal experiment are written deductions. We did not rebuild the upstream project.

Use Lean 4.34.1 with Mathlib on the search path. Compare the [inequalities](SharpStep.log), [signed sums](Signed.log) and [finite checks](forced.log).

~~~sh
lean -j1 -DautoImplicit=false SharpStep.lean | diff -u SharpStep.log -
lean -j1 -DautoImplicit=false Signed.lean | diff -u Signed.log -
python3 -B forced.py | diff -u forced.log -
~~~

[notes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/README.md#L37-L43
[good]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L14-L37
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L63-L79
[loss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Loss.lean#L75-L80
[unions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L42-L58
[admit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Unions.lean#L67-L80
[facts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/facts.tex#L5-L15
[winner]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L102-L120
[cap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Lifetimes.lean#L20-L34
[choose]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds.lean#L49-L77
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/or.tex#L17-L28
[paramslean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L110-L130
[small]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L58-L66
[avg]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Loss.lean#L90-L121
