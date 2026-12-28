# Note 199 · Do the two sharpness examples have the same influence?

**At tribe size eight, some 1,228 coordinates in one balanced instance of the paper's example have influence above one quarter. In the formal sharpness example every set of that size has influence below one in 30,000.** Both examples support [Theorem 2.1][team]. We checked the intervening factor of $t$ in the [printed argument][sharp]. It bounds sets of size $o(2^t)$, while the displayed certificates cost order $t2^t$. We recover the larger scale and the leading constant in the size needed to reach the theorem's target.

## A common finite calculation

Use [the disjoint rule][rule] with $N$ nations, $m$ tribes per nation and $t$ independent uniform bits per tribe. A tribe requires all its bits, a nation requires one tribe and the function requires every nation. Independent changes of bit orientation and unused bits leave the maximum [influence][def] at each budget unchanged.

Put $B=2^t$, $y=1-1/B$, $p=y^m$ and $F=(1-p)^N$. Let $M(k)$ be the largest influence of at most $k$ coordinates. For $k\le\min(m,tN)$ set

$$
D=(y^{m-k}-p)(1-p)^{N-1},\qquad r=\lfloor k/t\rfloor .
$$

Then
$$
\max\{D,(1-p)^{N-r}-F\}\ \le M(k)\le
D+\min\{kp/t,(1-p+pk/(tN))^N-F\}.
$$

Indeed, orient all bits positively. Influence equals the difference of the means with the selected coordinates fixed high and fixed low, by monotonicity. We bound the two changes from $F$ separately.

* **Low.** If $r_i$ tribes are touched in nation $i$, its success probability becomes $1-py^{-r_i}$. Merging two counts decreases their product, since $(1-px)(1-pz)-(1-p)(1-pxz)=p(x-1)(z-1)\ge0$ for $x,z\ge1$. Every merge fits since $\sum r_i\le k\le m$. Thus the greatest drop is exactly $D$, attained by touching $k$ different tribes in one nation.
* **High.** A tribe with $s$ selected bits multiplies the nation's failure probability by $1-(2^s-1)/(B-1)$. The subtracted fraction is at most $s/t$ by convexity. Products of these factors lose at most the sum of the fractions. Hence the sum of gains in nation probabilities is at most $pk/t$. The gain in the overall product is bounded by this sum, and the arithmetic-geometric mean inequality gives the other upper bound. Selecting one whole tribe in each of $r$ nations gives the stated lower bound.

## Where the examples separate

In the [paper's $h=t$ family][paper], take $N=B$. The paper leaves the rounding open. We choose the first $m$ with $F\ge1/2$. Write $L=\ln 2$. Then $pB=L+O(1/B)$ since the cutoff for $p$ is $1-\exp(-L/B)$ and each step multiplies $p$ by $y$. Consequently

$$
m/B=tL-\ln L+O(t/B),\qquad F=1/2+O(1/B).
$$

For $k=\lfloor\alpha tB\rfloor$ with $0\le\alpha<L$, $D\to0$ and the upper and lower bounds converge to **$2^{\alpha-1}-1/2$**. In particular all $o(tB)$ sets have vanishing influence. For fixed $0<\theta<1/4$ the minimum size reaching $\operatorname{Var}f-\theta$ is

$$
(\log_2(3/2-2\theta)+o(1))\,t2^t .
$$

Indeed the coefficient is strictly below $L$. Apply the limit just above and below that coefficient and use monotonicity.

[Lean's sharpness proof][lean] takes $m=2tB$. The [balancing step][balance] retains a subset of disjoint nations and fixes bit orientations. For the retained number $N$, $|F-1/2|\le p$ and $p\sim e^{-2t}$, hence $Np\to L$. At the same budgets with any fixed $\alpha<2$, both $D$ and $pk/t$ tend to zero. [The exact check](profiles.py) uses $t=8$, $k=1228$ and respectively $m=1511,4096$. The formal upper bound uses $D\le y^{m-k}-p$ and the sum bound, so it works for any nonempty retained subfamily.

## Check against all real influence budgets

The [single-coordinate formula][pivotal] gives total influence
$$
I=2Nmt\,p(1-p)^{N-1}/(By).
$$
In the printed family this is $L^2t^2-Lt\ln L+O(t^3/B)$. For each sufficiently large real budget $K$ take $t=\lfloor\sqrt K/L\rfloor-1$. Then $\sqrt I=tL-\tfrac12\ln L+o(1)<\sqrt K$ and $e^{\sqrt K}\le4B=o(tB)$. Thus **$c=1$ works in the full [formal sharpness statement][claim]**, which the [formal proof][constant] establishes with $c=L/12$.

No $c>1$ works within balanced disjoint nations of this form. Along any sequence with $F\to1/2$ and $I\le K\to\infty$, the smaller [certificate][cert] costs $\min(Nt,m)$. If $N,t$ both diverge, $Np\to L$, $m/B\sim\ln N$ and $I\sim Lt\ln N$. The natural logarithm of the smaller cost is at most
$$
\min(\ln N,tL)+O(\ln K)\le (1+o(1))\sqrt K .
$$
If $N$ stays bounded, $p$ is bounded away from zero and one, so $I$ is comparable to $t$ and $Nt=O(K)$. If $t$ stays bounded and $N$ diverges, $I$ is comparable to $m$. These cases suffice by subsequences. A certificate gives influence at least $\min(F,1-F)$, excluding vanishing influence. This last upper limit concerns only this family.

## Reproduction

[Profiles.lean](Profiles.lean) verifies the chord, merging and product-loss inequalities. The product probability arguments and limits are written proofs. [The integer checks](enumeration.log) compare both extrema with direct Boolean evaluation on small cubes, enumerate all occupancy patterns up to symmetry at the listed budgets $0\le k\le m$, and check the size-eight separation. No upstream rebuild was run. Use Python 3 and Lean 4.34.1 with Mathlib on LEAN_PATH. Compare [the Lean log](Profiles.log).

~~~sh
python3 -B profiles.py | diff -u enumeration.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Profiles.lean | diff -u Profiles.log -
~~~

[team]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/teams.tex#L11-L14
[sharp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/teams.tex#L45-L48
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/teams.tex#L22-L26
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Definitions.lean#L34-L39
[rule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Constructions/NationsOfTribes.lean#L46-L70
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Constructions/Tribes.lean#L54-L69
[balance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Constructions/Nations.lean#L52-L64
[pivotal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Constructions/NationsOfTribes.lean#L72-L88
[cert]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Constructions/NationsOfTribes.lean#L92-L100
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Statements.lean#L150-L155
[constant]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Constructions/Tribes.lean#L87-L111
