# Note 216 · A finite local rule with the exact edge law

See the [sharper construction](Narrow.md) for the final upper bound of 858 and the corresponding sufficient graph order. The larger radius below describes the first construction.

**Written extension.** Every cubic multigraph on $N\ge 2^{1966}$ vertices has a bisection cutting at most $0.1202N$ edges. This is the coefficient in [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L9-L19), with a smaller sufficient size than $2^{525000}$. Loops, parallel edges and disconnected graphs are allowed. The result uses the upstream [two lower bounds for same-color endpoints](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run.lean#L73-L77), not the stronger printed decimals. It does not identify the optimal graph-size threshold.

The proof makes two changes.

* The published rule truncates an infinite Gaussian sum and bounds the chance that a label changes. Instead we construct a **different** Gaussian field of radius 1,694. Its joint distribution on the entire set of labels needed at an edge is exactly the ideal distribution. Applying the same 241 updates gives radius 1,935.
* In the transfer to a finite graph we use the independent inputs in [Lemma 6.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L23-L30). This bounds the variance by the number of vertices within radius $R$ times $N/4$. The [original variance estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L53-L60) uses radius $2R$.

The construction realizes **actual tree messages and endpoint colors**. It does not require a table of lower bounds in finding 58 to be a probability distribution. It also does not claim the original truncated process has the exact ideal law, or that the finite graph after transfer preserves all tree correlations.

## 1. Which covariances are needed?

Use the [paper's field and updates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L14-L41). Put

$$
\tau=3/64,\qquad \sigma=1/8,\qquad r=\sqrt{1-\tau^2},\qquad \beta=r/\sqrt2.
$$

For a vertex $v$ the ideal field $Y_v$ receives one arc contribution from every other vertex $u$, from the first directed edge on the path from $u$ to $v$. Its coefficient is $\tau\beta^{\operatorname{dist}(u,v)-1}$. There is also independent vertex noise of standard deviation $\sigma$. These are centered jointly Gaussian variables, by convergence of the square-summable Gaussian series.

For two vertices at distance $d>0$, the common arc variables come from vertices off the path between them. Each of the two endpoints has two outgoing branches off the path and each interior vertex has one. At distance $j+1$ down any such branch there are $2^j$ common variables, with product of coefficients $\tau^2\beta^{d+2j}$. Summing $j\ge0$ gives $\beta^d$ per branch. For $d=0$ there are three branches. Therefore

$$
K_d=(d+3)\beta^d + \sigma^2\mathbf1_{d=0}.
$$

The [message recursion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Definition.lean#L36-L55) uses only labels within distance 241 of each endpoint. The union of those two balls has diameter at most $2\cdot241+1=483$. Matching $K_0,\ldots,K_{483}$ suffices for equality in law of the two colors, including every intermediate message in the computation.

## 2. A polynomial test for matching the covariances

Let $A$ be tree adjacency, $X=A/(2\sqrt2)$, and $A_d$ the matrix of the distance-$d$ relation. Use the Chebyshev polynomials $T_j(\cos\theta)=\cos(j\theta)$ and $U_j(\cos\theta)=\sin((j+1)\theta)/\sin\theta$. Put $B_0=1$ and $B_d=U_d-U_{d-2}/2$ for $d\ge1$, with $U_{-1}=0$. Counting neighbors toward and away from a root gives

$$
B_d(X)=2^{-d/2}A_d.
$$

Indeed $A_0=I$, $A_1=A$, $A_2=A^2-3I$ and $A A_d=A_{d+1}+2 A_{d-1}$ for $d\ge2$. Only polynomials in $A$ will be applied to random variables, so these operations always use finite sums.

On $t=\cos\theta$ for $0\le\theta\le\pi$ use the measure

$$
d\mu=\frac{12}{\pi}\frac{\sin^2\theta}{g(t)}\,d\theta,\qquad g(t)=9-8t^2.
$$

For every polynomial $Q$, $\int Q\,d\mu=Q(X)_{oo}$ at the root $o$. To check this on the basis $B_d$, expand
$1/g=(1+2\sum_{j\ge1}2^{-j}\cos(2j\theta))/3$ by a geometric series. This gives integral one for $B_0$ and zero otherwise, using
$4\sin^2\theta B_d=3\cos(d\theta)-2\cos((d+2)\theta)-\cos((d-2)\theta)$ for $d\ge1$.
In particular the $B_d$ are orthogonal, since $(A_iA_j)_{oo}=0$ for $i\ne j$. A coefficient of $B_d$ contributes $2^{-d/2}$ times that coefficient at distance $d$.

The continuous function encoding the desired covariance is

$$
S(t)=\sigma^2+\sum_{d\ge0}(d+3)r^d B_d(t)
=\sigma^2+\frac{N(t)}{D(t)^2},\quad
D(t)=1-2rt+r^2,\quad N(t)=(1-r^2)(3+\tfrac32 r^2-4rt).
$$

The equality follows by applying $3+r\,\partial_r$ to $\sum_{d\ge0}r^d B_d=(1-r^2/2)/D$. The series converges uniformly on $[-1,1]$ by $|U_d|\le d+1$. Thus it suffices to find a polynomial $Q$ with

$$
\int (Q-S)B_d\,d\mu=0 \quad (0\le d\le483)
$$

and positive on the **larger** interval $[-s,s]$ with $s=3/(2\sqrt2)$. Section 4 explains why the larger interval suffices to realize this covariance by a local rule.

## 3. The exact polynomial certificate

Set $h=484$, $x_0=(r+r^{-1})/2$, $c=N(x_0)/g(x_0)>0$, and

$$
\delta=\frac{r^{-1}-r}{2}\left(\frac{N'(x_0)}{N(x_0)}-\frac{g'(x_0)}{g(x_0)}\right).
$$

Here $1<x_0<s$. Let $F(z)=\sum_{j=1}^7 a_j z^{hj}$, with $a_3=0,\ a_4=9/50,\ a_5=-2/25$. Solve for the other four coefficients using

$$
F(r)=rF'(r)=0,\qquad F(1/r)=1,\qquad F'(1/r)/r=\delta.
$$

This is a rational system, since $h$ is even, $r^2=4087/4096$, and $c,\delta$ are rational. [The exact check](covariance.py) verifies nonsingularity by four nonzero pivots and solves it by elimination. Put

$$
P(t)=2\sum_{j=1}^7 a_j T_{hj}(t),\qquad
Q(t)=\sigma^2+\frac{N(t)-c\,g(t)P(t)}{D(t)^2}.
$$

**Polynomiality.** Under $t=(z+z^{-1})/2$, $P(t)=F(z)+F(z^{-1})$. At $z=1/r$ the four interpolation conditions give $P(x_0)=1$ and $P'(x_0)=(N/g)'(x_0)/c$. Thus $N-cgP$ has a double zero at $x_0$, the zero of $D$. Consequently $Q$ is a polynomial of degree $7h=3388$.

**The first 484 moments.** Take $z=e^{i\theta}$. Since $D=(1-rz)(1-r/z)$,

$$
\frac{F(z)}{D^2}=\frac{z^2}{(1-rz)^2}\frac{F(z)}{(z-r)^2}.
$$

The last quotient is a polynomial divisible by $z^h$, since $F$ vanishes to order at least two at $r$ and to order at least $h$ at zero. The Fourier series on the right starts at frequency $h+2=486$ and converges absolutely. The reflected part contributes only negative frequencies of magnitude at least 486. In $(Q-S)d\mu$ the factor $g$ cancels. What remains to integrate against $P/D^2$ is a constant times $\sin^2\theta B_d(\cos\theta)$, a cosine polynomial of degree at most $d+2\le485$. The required moments therefore agree exactly.

**Positivity on $[-1,1]$.** The six nonzero coefficients, with errors below $1/2000$ each, are
$(0.097,-0.236,0.180,-0.080,0.294,-0.145)$ in index order. Only four were rounded. For $H(y)=2\sum a_jT_j(y)$ with these rounded values, the largest Bernstein coefficient over the 64 equal subintervals of $[-1,1]$ is $956909734457/1174405120000<0.83$. Each polynomial value is a convex combination of its Bernstein coefficients on that subinterval. Restoring the coefficients changes the bound by less than $0.004$, since $|T_j(y)|\le1$. Hence $P(t)=H_{\rm exact}(T_h(t))<0.84$. The quadratic

$$
N(t)+\sigma^2D(t)^2-0.84\,c\,g(t)
$$

has positive leading coefficient and negative discriminant, working in the variable $rt$. Its minimum exceeds $0.000046$. This proves strict positivity here. The [log](covariance.log) records these rational checks.

**Positivity beyond 1.** For every $k\ge3$ up to $7h$,

$$
0\le T_{hj}^{(k)}(1)\le (j/7)^{2k}T_{7h}^{(k)}(1).
$$

For $k\le n$ use $T_n^{(k)}(1)=\prod_{i=0}^{k-1}(n^2-i^2)/(2k-1)!!$, obtained successively from $(1-t^2)T_n''-tT_n'+n^2T_n=0$. For $k>n$ the derivative is zero. The exact check gives $-a_7-\sum_{j<7}\max(a_j,0)(j/7)^6>0.022$. Thus all Taylor coefficients of $P$ at 1 of orders 3 through $7h$ are negative, so $P'''<0$ on $[1,\infty)$.

On $[1,s)$ the third derivative of $N/g$ is positive. Its partial fractions have positive coefficients at $1/(s-t)$ and $1/(s+t)$ whose ratio is $(a-4rs)/(a+4rs)>1/40$ for $a=3+3r^2/2$, whereas $((s-t)/(s+t))^4<1/32^4$. Write $J=P-N/(cg)$. Then $J'''<0$, $J(1)<0$ as $P(1)<0.84$ and $N(1)>0.84c\,g(1)$, and $J(x_0)=J'(x_0)=0$. The interpolation remainder at nodes $1,x_0,x_0$ gives

$$
J(t)=J(1)\frac{(t-x_0)^2}{(1-x_0)^2}
+\frac{J'''(\xi)}6(t-1)(t-x_0)^2\le0
\qquad(1\le t<s).
$$

For distinct evaluation points this follows by subtracting the displayed quadratic and a multiple of $(t-1)(t-x_0)^2$ that vanishes in the difference at $t$, then applying Rolle's theorem three times. At the nodes use the stated equalities. Hence $N-cgP\ge0$ here, and $Q\ge\sigma^2$ also at $x_0$ and $s$ by continuity. For $-s\le t\le-1$ the numerator can only increase upon replacing $|t|$ by $t$, because $P$ and $g$ are even and $N$ is decreasing. This finishes the positivity proof.

## 4. Realizing the polynomial on the actual tree

Write $Q(\lambda/(2\sqrt2))=f(\lambda)^2+(9-\lambda^2)b(\lambda)^2$ with real polynomials of degrees at most 1,694 and 1,693. Here is a short factorization proof. Substitute $\lambda=3\cos\theta$. The result is a strictly positive real even trigonometric polynomial of order $2k=3388$. Writing $z=e^{i\theta}$ and multiplying by $z^{2k}$ gives a real reciprocal polynomial of degree $4k$ with no roots on the unit circle. Its roots pair across the circle by reciprocation, and the $2k$ inside roots are closed under conjugation. Their monic polynomial times its reciprocal agrees with the original up to a positive scalar, as seen at $z=1$. The trigonometric polynomial is consequently $|H(z)|^2$ for a real polynomial $H$ of degree $2k$. The real and imaginary parts of $z^{-k}H(z)$ are a polynomial in $\cos\theta$ of degree at most $k$ and $\sin\theta$ times one of degree at most $k-1$. Rescaling gives the claimed decomposition.

Use the [allowed vertex and arc Gaussians](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Definitions.lean#L45-L72). At each vertex subtract the mean of its three outgoing arc Gaussians from each of them and multiply by $\sqrt3$. The three new variables have variance two and pairwise covariance minus one. Let $V_w$ be the sum of the three such variables entering $w$. Its covariance matrix is $9I-A^2$, since the diagonal is six, two vertices at distance two share exactly one contributing owner with covariance minus one, and all other off-diagonal terms vanish. With $Z$ the independent vertex Gaussians form

$$
\widetilde Y=f(A)Z+b(A)V.
$$

This is a measurable automorphism-equivariant field with covariance $Q(X)$. The first term uses radius at most 1,694 and the second uses radius at most $1,693+1$. The labeling and message rules respect all tree automorphisms, so their composition is a local rule of radius $R=1935$. Section 2 gives equality with the ideal law through distance 483, exactly what Section 1 requires.

## 5. Transferring to finite cubic graphs

Apply the [upstream transfer](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L40-L80) to this rule. Reveal the $N$ independent uniform variables in any fixed order. For each red indicator $Y_w'$ let $D_{iw}$ be its conditional-expectation increment on revealing variable $i$. It vanishes unless $w$ lies within distance $R$ of $i$, by independence and locality. Thus at most $b_R=3\cdot2^R-2$ increments are potentially nonzero at each reveal. Orthogonality of martingale increments and Cauchy–Schwarz give

$$
\operatorname{Var}\sum_w Y_w'
=\sum_i \mathbb E(\sum_w D_{iw})^2
\le b_R\sum_{i,w}\mathbb E D_{iw}^2
=b_R\sum_w\operatorname{Var}Y_w'\le b_R N/4.
$$

As in the [rebalancing proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L42-L60), the expected cut size is at most $3\nu N/2$, and the expected absolute imbalance is at most $\varepsilon N+\sqrt{b_R N/4}$. Some outcome therefore yields a bisection cutting at most

$$
(3\nu/2+\varepsilon)N+\sqrt{b_R N/4}+2.
$$

For the true red-red and blue-blue probabilities $a',b'$ we have $\nu=1-a'-b'$ and $\varepsilon=|a'-b'|/2$ by equal endpoint marginals. The earlier audit's two-event calculation now has **no truncation loss**. The [ideal lower bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run.lean#L73-L77) give

$$
3\nu/2+\varepsilon
=\max(1.5-a'-2b',1.5-2a'-b')
\le0.120181,
$$

using $a'\ge0.4599418$ and $b'\ge0.4599386$. At $N\ge 2^{1935+31}$ the square-root correction per vertex is below $0.0000187$. Adding $2/N$ still leaves a total below $0.1202$.

## Reproduction and limits

Run **python3 -B covariance.py** and compare with [covariance.log](covariance.log). This checks the rational interpolation system, the degree-seven polynomial bound, the quadratic and derivative inequalities, the needed spherical averages and the graph-size budget. The field construction, moment argument and transfer refinement are written proofs. This check does not replay the large upstream numerical proof or establish a lower bound on the radius needed by other rules.
