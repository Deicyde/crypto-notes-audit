# Note 150 · How often does the restriction step actually fail?

**[Theorem 1.3][intro] survives.** The proof has to choose a good set of variables *after* seeing which variables are available. With probability tending to one, the same sample contains both a good choice and a choice on which every pair of coefficients fails the correlation test. We checked the order of choice in [the paper][condition] and [Lean][definition], and derived the sharp threshold for that exact test.

Write $m=2b$, $n=4b-1$ and keep $\gamma=0.8$. For either [the paper's choice][sample] $d=2\lceil\sqrt{m\log_2 m}/2\rceil$ or [Lean's choice][lean] $d=3\lceil\sqrt{b\log_2 b}\rceil$, the test eventually holds for fixed positive $\varepsilon$ **exactly when**
$$
\varepsilon<\varepsilon_* = 0.373364617701674\ldots,\qquad
1-\varepsilon_*+\varepsilon_*\ln\varepsilon_*=\varepsilon_*\ln 2.
$$
The paper uses $1/40$ and Lean uses $0.01$. For both, the probability of having no good choice is asymptotic to the probability of having **fewer than $d$ variables in total**. This threshold concerns a premise in the proof. It does not bound the best possible circuit lower bound.

## A test with no loss from the fixed bits

For chosen positions $I$ among the $x$ variables and $J$ among the $y$ variables, $|I|+|J|=d$, fix an arbitrary reference coefficient string $a'$. The difference $G=a+a'$ is uniform. The product of the two signs on a restricted cube has exponent
$$
x^\top M y+u^\top x+v^\top y+w,\qquad M_{ij}=G_{i+j}.
$$
Summing over $x$ first leaves only $My=u$, so absolute correlation is at most $2^{-\operatorname{rank}M}$. With all outside bits zero this is exact. Hence the requirement for **every** fixed exterior and reference string is equivalent to
$$
\Pr_G(\operatorname{rank}M<\varepsilon d)\le2^{-d^{1.8}}.
$$
The [paper's rank bound][rank] suffices. No union over exterior assignments is needed. If the smaller side $s$ is below $\varepsilon d$, every pair fails at zero exterior. Each sampled side contains at least $(1-\varepsilon/2)d$ positions with probability tending to one. We can then choose an unbalanced set that fails. [The criterion][criterion] only requires one good set and takes it before bounding the correlations.

## Which samples have no good set?

Fix $0<\varepsilon<1/2$, $\delta=(1/2-\varepsilon)/2$, $\theta=\lceil d^{0.85}\rceil$. Except on samples of probability $\exp(-\Omega(d\ln d))$, **every** choice with $s\ge\lceil\varepsilon d\rceil+\theta$ works.

To see this, apply the [disjoint-pair argument][delete] on each sampled side. Put $p=d/b$, $w=\lceil d^{0.1}/2\rceil$, $N=\lceil\delta d/(2w)\rceil$. A nonzero difference occurring at least $d^{0.1}$ times gives $w$ disjoint pairs of that difference by taking alternate edges in paths. The probability of $N$ disjoint such collections on one side is at most
$$
\big[b(e b p^2/w)^w\big]^N=\exp(-\Omega(d\ln d)),
$$
since $bp^2=O(\ln d)$ and $b\le d^2$. Otherwise deleting a maximal packing costs less than $\delta d$ positions and leaves every difference multiplicity below $d^{0.1}$.

Take the larger chosen side as rows, keeping its undeleted positions. Keep any $\lceil\varepsilon d\rceil+\theta$ original columns on the other side. Rank below $\varepsilon d$ would yield $\theta$ kernel vectors with distinct leading positions. For fixed such vectors the translated row sets have pairwise intersections of size at most $d^{0.1}$. The number of distinct leading coefficient indices is at least
$$
(1/2-\delta)d\theta-\binom{\theta}{2}d^{0.1}.
$$
Equations with distinct leading indices are independent. There are at most $2^{(\lceil\varepsilon d\rceil+\theta)\theta}$ choices of the vectors. The probability bound is therefore $2^{-(\delta-o(1))d\theta}\le2^{-d^{1.8}}$ eventually. Deletion was only used to test a submatrix.

Let $X,Y$ be the independent sampled counts, each binomial with $b$ trials and mean $d$. If $X+Y\ge d$ and each side reaches the displayed minimum we can choose such a set. Conversely $X+Y<d$ or $X<\varepsilon d$ forces failure. With $I(t)=1-t+t\ln t$, these bounds give
$$
-\frac1d\ln\Pr(\text{no good choice})\longrightarrow
\min\{1-\ln 2,\ I(\varepsilon)\}.
$$
Indeed the binomial point mass at $j$ with $j/d$ in a fixed compact subinterval of $(0,\infty)$ has logarithm $-dI(j/d)+O(\ln d)$ by Stirling and $d^2/b=O(\ln d)$. The same estimate applies with mean $2d$ to the sum. Below the mean the largest term gives the tail up to a polynomial factor. At both published constants $I(\varepsilon)>1-\ln 2$, so the non-shortage failures are negligible even relative to the shortage probability.

**The endpoint fails.** At $\varepsilon=\varepsilon_*$ take $X=\lfloor\varepsilon d+d^{0.8}/2\rfloor$, $Y=d$. For any choice, forcing $\max(0,s-\lceil\varepsilon d\rceil+1)$ columns on the smaller side to vanish forces rank below $\varepsilon d$. It fixes fewer than $d^{1.8}$ coefficient bits. Every choice fails. The logarithm of the probability of these two counts is
$$
-dI(\varepsilon)-\tfrac12\ln(\varepsilon)d^{0.8}+o(d^{0.8}),
$$
strictly above $-\varepsilon d\ln 2$ eventually. Larger values only make the test harder. Below the unique root both rates exceed $\varepsilon\ln2$.

## Back to the circuit bound

For a numerical check use the paper's $d$ and $\varepsilon=1/3$. In the [union bound][union] and [criterion][criterion] take $\eta=1/128$, $\kappa=1/32$, $c=1/768$. Then $\log_2(4e/\eta)<11$, $11\eta<\varepsilon/3$, $11\kappa<\gamma/2$, and $c=\kappa/24\le\eta/2$. Set $k=\lfloor\sqrt{m\log_2 m}/1600\rfloor$. We have $kd/(m\log_2 d)\to1/800<c$ and $k\le cd$ eventually. The [restriction step][last] gives correlation at most $2^{-k}$. The [cover bound][cover] gives $2^k\le8(\text{size}+n+2)+1$, hence size at least $2^{k-4}$ eventually. In particular the [same conclusion][main] holds with exponent $\sqrt{n\log_2 n}/2300$ for sufficiently large $n=4b-1$. The [formal gate model][gates] includes the paper's circuits.

This is a written specialization and independent probability argument. We did not rebuild Lean. [The script](threshold.py) checks every mask, coefficient difference and exterior through $b=4$, zero-column tests through $b=5$, and the two endpoint signs for the decimal bracket using rational bounds on the logarithm series. See [the log](threshold.log). The finite tests do not establish the asymptotic estimates.

~~~sh
python3 -B threshold.py | diff -u threshold.log -
~~~

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/tex/intro.tex#L32-L34
[condition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/tex/product.tex#L10-L17
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Product/Criterion.lean#L73-L85
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/tex/product.tex#L46-L48
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Product.lean#L113-L145
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/tex/product.tex#L75-L92
[criterion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Product/Criterion.lean#L94-L133
[delete]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/tex/product.tex#L64-L70
[union]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/UnionBound.lean#L90-L101
[last]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Product/Criterion.lean#L136-L150
[cover]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Cover.lean#L171-L186
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Main.lean#L57-L69
[gates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Sanity.lean#L18-L29
