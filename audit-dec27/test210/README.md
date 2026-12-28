# Note 210 · Calibrating the cubic test near perfect acceptance

**[Corollary 1.2][paper] and [Lean][goals] agree.** The following direct argument checks what happens at high acceptance. For **every** prime, including two, let $R$ be the fraction of ordered tests that reject $F:\mathbb F_p^n\to\mathbb F_p$, and let $d$ be the fraction of inputs on which $F$ differs from its nearest ordinary cubic (degree at most three). Then

$$
R<1/64\quad\Longrightarrow\quad R/16\le d\le R/12,
$$

and the nearest cubic is unique **as a function**. Consequently $1-R\ge1/p+\varepsilon$ in this regime guarantees agreement at least $1/p+\varepsilon$. The exponent one is optimal here, since taking $F$ cubic and $\varepsilon=1-1/p$ rules out a smaller exponent. The leading constant $1/16$ in $d=R/16+O(R^2)$ and the worst quadratic corrections below are sharp. No optimality is claimed for the cutoff or for $1/12$.

## Which theorem does this check?

[Theorem 1.1][inverse] starts with a bounded complex function and $0<\delta\le1/2$. Its witnesses differ at two. The corollary starts with a **field-valued** function and has no such cap on $\varepsilon$. Its [paper proof][deduction] passes a nontrivial frequency to the inverse theorem at $\varepsilon/2$. [Lean extracts][frequency] norm at least $\varepsilon$, which suffices. It [invokes the theorem][application] at $\varepsilon/2$ and obtains agreement advantage at least $(\varepsilon/2)^C/p$ using the [largest atom][atom]. The paper uses the weaker $(\varepsilon/2)^C/(2p)$. Both absorb the fixed losses into a power chosen before $n,\varepsilon,F$, since $\varepsilon\le1-1/p$. Whether a random table passes with probability exactly $1/p$ is [a separate question](../../v1-audit/210/README.md).

The direct estimate below applies only when the actual acceptance exceeds $63/64$. It needs neither the inverse theorem nor its cutoff. It says nothing about general complex functions or general positive advantage. In particular, [the binary theorem][binary] guarantees nonclassical phase correlation. [Upstream proves][failure] that binary acceptance at least $1/2+2^{-49}$ can coexist with arbitrarily small agreement advantage over $1/2$ against all ordinary cubics. There is no conflict with the high-acceptance estimate.

## Checked correction argument

Use the [source derivative][difference] $D_hF(x)=F(x+h)-F(x)$. Write $D_s$ for the four successive differences along an ordered tuple $s$. The base point and each direction are independent uniform draws, **including zero and coincidences**. In particular, $R$ has denominator $N^5$ for $N=p^n$, including $n=0$.

1. Fix $x$. Changing one direction $a$ to an independent $b$ changes a derivative by a fourth difference with direction $a-b$ and base $x+b$. These two are independent uniform. Comparing two independent direction tuples one coordinate at a time gives disagreement probability at most $4R$. Averaging over the first tuple yields a value $q(x)$ such that $\Pr_s[D_s F(x)\ne q(x)]\le4R$ at **each** $x$.
2. Fix any target cube $x,h$. For independent uniform $v_i$, expand each operator using $D_{h_i}=D_{v_i}-T_{h_i}D_{v_i-h_i}$, where $T_aF(x)=F(x+a)$. Indeed $(T_v-I)-T_h(T_{v-h}-I)=T_h-I$. Each subset $J$ contributes the sign $(-1)^{|J|}$, base $x+\sum_{i\in J} h_i$, and a marginally uniform tuple with coordinates $v_i-\mathbf1_{i\in J}h_i$. The union bound on sixteen **occurrences** is $64R<1$. For some $v$ every term equals its predicted value before applying the sign. The signed sum of these predictions is $D_hq(x)$ because the order is even. At odd orders the sign would be reversed. No independence between the sixteen terms is needed.
3. Thus $P=F-q$ has every fourth difference zero. Wherever $q(x)\ne0$ at least $1-4R$ of the derivatives reject, giving error fraction $d_0\le R/(1-4R)<1/60$.
4. For any candidate cubic, let $e$ be its error fraction. The checked bounds are $16e-240e^2\le R\le16e$. For the induction at order $k$ the leading factor is $2^k$ and the loss is $2^k(2^k-1)e^2$. Differencing an error function gives support fraction at most $2e$ and on average at least $2e(1-e)$, by counting pairs with exactly one nonzero value. The induction then uses the squared upper bound. In particular distinct cubics have distance at least $1/15$ by applying the lower bound at $R=0$. This makes $P$ uniquely nearest and gives $12d\le R\le16d$.

[Counts](Counts.lean), [Variation](Variation.lean), [Expansion](Expansion.lean), [Correct](Correct.lean), [Bounds](Bounds.lean) and [Calibration](Calibration.lean) prove these steps in Lean using integer counts, a nonempty translation-invariant finite enumeration and additive abelian groups. The final `calibration` theorem deduces nonemptiness from the strict inequality. This is a standalone Std proof. The correspondence with the pinned Mathlib definitions and the following polynomial identification are written arguments.

Enumerating all elements once satisfies translation invariance by bijectivity. The nested means in [`CubicTest`][goals] count precisely the same ordered draws. [Upstream][annihilated] proves the implication from degree to vanishing. Conversely, interpolate on each coordinate to obtain the unique representative with individual degrees below $p$. If its largest total degree were $r\ge4$, take a monomial of that degree and apply $r$ unit-coordinate differences with its multiplicities. This kills every other monomial, leaving its coefficient times a product of nonzero factorials. Vanishing of all fourth differences precludes this. This also explains why uniqueness concerns evaluated functions.

## Sharpness and signed cancellation

Let $m$ count erroneous occurrences among the sixteen vertices for any candidate cubic, $k$ the number of unordered pairs of such occurrences whose signed error values cancel, and $z$ the rejection bit. Then

$$
m\le z+\binom m2+k\le m+4\binom m3 .
$$

Both inequalities are equalities for $m\le2$. For larger $m$ use $k\le\binom m2$ and $0\le z\le1$. Any three distinct **labels** of the binary cube are affinely independent over every prime field. On a coordinate separating a chosen pair the parameter of any third point on their line would have to be zero or one. Hence their three evaluations under random $x,h$ are independent uniform even though the realized vertices can coincide.

For $e>0$ write $\mu(a)$ for the conditional distribution of a nonzero error. Let $A=\sum_a\mu(a)^2$ and $B=\sum_a\mu(a)\mu(-a)$. Opposite signs require equal values (64 pairs) and equal signs require negatives (56 pairs). Taking means gives

$$
R=16e-Ce^2+E,\qquad C=120+64A+56B,\qquad 0\le E\le2240e^3.
$$

For odd $p$, $A+B\le1$ because $a$ and $-a$ are distinct on the support. Thus $C\le184$, attained for constant nonzero amplitude. At two, $C=240$. For any fixed prime the minimum is $120+120/(p-1)$, attained for uniform nonzero amplitudes. Indeed $64A+56B=60(A+B)+4(A-B)$ and $A\pm B=\tfrac12\sum_a(\mu(a)\pm\mu(-a))^2$, so Cauchy gives $A+B\ge2/(p-1)$.

For a nearest cubic and $0<R<1/64$, this yields
$$
d=R/16+C R^2/4096+O(R^3).
$$
The absolute remainder is at most $R^3/3$. Subtracting the two leading terms gives $(C/16)(d^2-R^2/256)-E/16$. The two nonnegative quantities being subtracted are at most $450d^3$ and $140d^3$, using $0\le d-R/16\le15d^2$ and $d\le R/12$. For fixed $p$, alter one value of the zero function, or one value for each nonzero amplitude, and let $n$ grow. Once the altered fraction is below $1/30$, the separation bound makes zero uniquely nearest. These realize both limiting quadratic coefficients. At $e=0$, $R=0$ directly.

[Pairs.lean](Pairs.lean) proves the pointwise inequality, its sum **given the moment identities**, and the odd-prime disjointness bound. The independence argument, moment identification, minimum coefficient and inversion are written here.

## Exact one-error check

For the indicator of zero, [check.py](check.py) gives the following rejection counts among the $N^5$ tests, also valid for small dimensions where zero need not be nearest.

| Characteristic | Rejected tests |
| --- | --- |
| $2$ | $16(N-1)(N-2)(N-4)(N-8)$ |
| $3$ | $16N^4-184N^3+852N^2-1656N+972$ |
| $\ge5$ | $16N^4-184N^3+916N^2-1968N+1220$ |

Here a cube is a linear map from $\mathbb F_p^5$ into the input space, applied to labels $(1,u)$ for $u\in\{0,1\}^4$. The labels in the kernel are closed under taking the span and intersecting back with the label set. The script generates all such sets by adding one label and closing. A set of rank $r$ lies in the kernel in $N^{5-r}$ maps. Subtracting all strict supersets in descending order gives exact counts. Reject precisely when the signed sum over the kernel labels is nonzero modulo $p$.

For $p\ge5$ the closure family is constant. Subtract one chosen label from the others and reflect the columns where it had a one. The resulting differences are binary up to column signs, with at most four columns. The script exhausts binary square minors through size four, whose maximum absolute determinants are $1,1,2,3$. Thus all ranks are unchanged at these primes. The possible absolute signed totals there are $0,1,2,3,4,6$, so the rejection criterion is unchanged too. Direct enumeration cross-checks every kernel count in small spaces, including every ordered test over $\mathbb F_2^4$. Separate tests cover mixed error amplitudes and the auxiliary-direction expansion.

## Replay

```sh
sh replay.sh > replayed.log
cmp verified.log replayed.log
```

The [script](replay.sh) compiles the seven local files with Lean 4.34.1 and Std in a fresh directory, uses one worker, treats warnings as errors, checks 51 axiom reports and compares the Python output to [expected-python.log](expected-python.log). The [Lean transcript](verified.log) and [independent Python output](verified-python.log) reproduce the expected results. The upstream project is outside this replay.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/intro.tex#L37-L46
[inverse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/intro.tex#L17-L31
[deduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/cubic.tex#L69-L75
[goals]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Statements.lean#L14-L33
[difference]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Definitions.lean#L17-L29
[frequency]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/CubicTest.lean#L49-L67
[atom]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/CubicTest.lean#L36-L47
[application]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Main.lean#L57-L79
[binary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Main.lean#L81-L95
[failure]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Nonclassical.lean#L139-L148
[annihilated]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Converse.lean#L19-L41
