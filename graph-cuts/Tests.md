# Note 185 · Removing the affine test from a modified reduction

**Written extension.** A variation of the paper's reduction gives a strict gap of $1+2^{-78}$ for Minimum Bisection and $1+2^{-80}$ for Uniform Sparsest Cut. These compare with $1+2^{-89}$ and $1+2^{-93}$ in [the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/intro.tex#L8-L34). The changes increase the excess over one by factors of 2,048 and 8,192 respectively. Both remain tiny. This is an improvement to this particular argument. The paper itself cites stronger external work.

The [original mixture](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L40-L54) spends 390 of 512 parts testing that blocks are affine. Below, a distribution over linear functions takes the place of rounding to one nearest affine function. This requires modifying the constraint test when a point occurs twice. We keep the [same PCP theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/pcp.tex#L26-L35), its parameter $j=91$, the [same scattering](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L93-L124) and use the [cheaper parity gadget](Corners.md). None of these changes are needed for the stated results.

## 1. Three tests and one provision for repeated points

Write $q=4^{91}$, $\gamma=2^{-52}$. Keep the original variables $(x,p)$ with $p$ in the binary space $\mathcal Q$ of [quadratic functions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L24-L35). Use integer weights 33 for complement, 88 for product and 2 for the constraint test, divided by 123. Complement and product are unchanged.

For a constraint with eleven pairs $(x_i,Q_i)$, sum all polynomials at each repeated point into its **first** slot and put the zero polynomial at its other occurrences. Call the resulting quadratic polynomials $P_i$. The points and their uniform one-slot marginals do not change. The value of the whole constraint on every assignment is identical. Choose a uniform field scalar $c$ and independent uniform $p_i\in\mathcal Q$. Form

$$
a_i=\mathbf 1_{\operatorname{Tr}(cP_i)\equiv0},\qquad d_i=\operatorname{Tr}(cP_i)+a_i.
$$

Use the parity equation with pairs $(x_i,p_i),(x_i,p_i+d_i)$ and right side $\sum_i a_i$ modulo two. Each shift is nonzero, including the dummy shift 1 at a zero polynomial. Each slot remains uniform in the full variable set. All operations on the alphabet have constant cost for fixed $j$. The original [explicit multiset convention](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/pcp.tex#L8-L13) still applies.

On a satisfiable circuit the honest assignment $U_f(x,p)=p(f(x))$ is balanced by translation by 1. It satisfies the complement and constraint tests, and violates one quarter of the product tests by [the evaluation lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L28-L36). Its violation rate is $\alpha=22/123$.

## 2. An exact representation of the pair tests

Fix any bit assignment $U$ and let $F_x(p)=(-1)^{U(x,p)}$. With normalized Fourier coefficients on the finite binary vector space define $\mu_x(y)=\widehat F_x(y)^2$ on linear functionals $y$ of $\mathcal Q$. Parseval makes this a probability distribution. For each shift $d$, orthogonality gives

$$
\mathbb E_p F_x(p)F_x(p+d)=\sum_y\mu_x(y)(-1)^{y(d)}.
$$

Thus the XOR of the two answers has exactly the law of $y(d)$ for $y\sim\mu_x$, even if the table is far from affine. Conditional on a constraint and $c$, its eleven pair XORs are independent because their $p_i$ are independent. In the representation, sample the eleven functionals independently of $c$ and independently across slots, even at repeated points.

Let $\beta_0$ be the probability for uniform $x$, $y\sim\mu_x$ that $y(1)=0$. Let $\beta_1$ be the probability that $y(1)=1$ but $y$ is not evaluation at a point. The complement rejection rate is $\beta_0$. By the [rank calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L28-L36) the product rejection rate is at least

$$
\tfrac14(1-\beta_0)+\tfrac18\beta_1.
$$

For soundness, sample one global functional independently at every point, using the appropriate $\mu_x$. If it is evaluation at $z$, set $f(x)=z$, and otherwise choose a fixed default. Independently draw a uniform PCP constraint. Use those global functionals in the first occurrences and fresh independent samples at other occurrences. This has exactly the independent slot law conditional on the constraint.

The PCP fails on the sampled $f$ with probability at least $\gamma$ on a no-instance. With probability at most $11(\beta_0+\beta_1)$ some sampled slot fails to be evaluation. Whenever the PCP fails and all slots are evaluations, the residual of the parity test is the trace of $c$ times the nonzero PCP residual. This uses the grouped polynomials. The samples on repeated dummy slots evaluate only constants and cannot change the answer. These events are independent of $c$, so the test rejects with probability at least $(\gamma-11(\beta_0+\beta_1))/2$. The factor of one half applies to the entire difference.

Adding the three bounds with weights $33,88,2$ cancels both error coefficients and gives $22+\gamma$. Thus the first system has soundness violation rate at least $\alpha+\gamma/123$. The sampling argument is a proof about an arbitrary assignment. The reduction itself never samples a Fourier coefficient.

## 3. Scattering and the actual mean pair count

The [paper's scattering proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L126-L146) applies term by term. Here are the hypotheses it needs.

* The probability of **any repeated variable** in a first-system row is at most $1/q$. Complement pairs never coincide. A product pair can coincide only when the product of the two affine functions vanishes, with probability at most $3/|\mathrm{Aff}|$. Within a constraint the two members of each pair always differ and different pairs have independent uniform offsets. Use $\binom{22}2/|\mathcal Q|$ there. Both bounds are below $1/q$ since $|\mathcal Q|\ge|\mathrm{Aff}|=2q^4$.
* An honest block is unchanged by the parity of its 255 scattered entries. For soundness, sample one scattering choice per old variable. For rows with distinct variables the joint law is exactly the independent scattering per slot of the reduction. On the other rows charge the entire collision probability. Thus the new violation gap is at least $G=\gamma/123-1/q$.
* For each type, each old slot is uniform. Two different scattered entries have sign correlation within $\eta=5/2^{91}$ of the squared mean $\mu^2$, by the [same-slot and different-slot estimates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L134-L142). This only requires uniform single-slot marginals and independent scattering across slots. The pair count must be weighted by the actual arities.

The new arities are 510 and 5,610 with masses $121/123$ and $2/123$. Put

$$
P=\tfrac14\mathbb E\binom n2=15723895/164<96000,
\qquad c_{n,a}=\lfloor(n/2-a)^2/2\rfloor+n(n-1)/8-a/2.
$$

Let $\bar c$ be the actual row average of this last expression. Since the separation indicator for two bits is half of one minus their sign product, [the gadget identity](Corners.md) yields

$$
\left|\Psi(U)/J-\bar c-\tfrac12\operatorname{viol}(U)+P\mu^2\right|\le P\eta,
$$

where $J$ is the number of equations and $\Psi$ is the sum of minimized costs. Define

$$
U_0=\bar c+\alpha/2+P\eta,\qquad D=G/2-2P\eta,\qquad V_0=U_0+D.
$$

The balanced honest assignment costs at most $J U_0$. Every assignment on a no-instance costs at least $J(V_0-P\mu^2)$. The [rational checks](constants.py) give $0<U_0<V_0<192000$ and $D>2^{-78}U_0$. The right side of a constraint may depend on the instance. Checking both constant extremes suffices by affinity.

## 4. Passing to simple unweighted graphs

**Bisection.** Use [the paper's cliques and fillers](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L27-L49) with $k=5610$, $B=k^2J$ and one filler per retained auxiliary. Attach the variable edges at distinct slot positions within each variable clique, even on rows with repeated names. Attach the reduced anchor edges to distinct vertices in their cliques. There are fewer than $B$ auxiliaries, so a bisection that splits no clique separates the anchors and balances the variables. Every balanced assignment is realized at minimum cost by opposite fillers. A split alone costs $B-1>JV_0$. With threshold $b=\lfloor JU_0\rfloor$, yes-instances admit a bisection of cost at most $b$ and no-instances have cost above $(1+2^{-78})b$. The [cubic conversion](Clouds.md) transfers the strict factor as well, using $p=2^{78}+1$, $q=2^{78}$ in its modified version.

**Uniform Sparsest Cut.** Use the [second construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/graph.tex#L52-L76) with no fillers. Repeat every equation $m$ times, where $m$ is the number of variables, and now let $J$ be the repeated list length. Take $B=2^{110}J$, $F=800000$, and link each variable clique to each anchor clique by a matching of size $FJ/m$. This is integral and fits. Define

$$
\theta=4J/[9(mB)^2],\qquad S=F+V_0,\qquad b'=(F+U_0)\theta .
$$

The honest cut costs at most $(F+U_0)J$ crossing edges and has at least $3mB/2$ vertices on each side. Its sparsity is at most $b'$. For soundness, $S<992000$, $2F>4S/3$ and $S>9P$.

* Splitting any clique gives sparsity at least $(B-1)/(2mB)^2>S\theta$, since the order is at most $4mB$. A side of auxiliaries alone has at least four outgoing edges per vertex, giving sparsity at least $1/(mB)>S\theta$.
* Otherwise both sides have non-auxiliary sizes $n_0,n_1\ge B$. Adding the at most $2806J$ auxiliaries increases the product of sizes by a factor at most $(1+2806/2^{110})^2<1+2^{-96}$.
* If the anchors agree, a fraction $\rho$ of variable cliques opposite them gives $2F\rho J$ crossing matching edges and $\theta n_0 n_1\le4\rho J/3$. If they disagree, the crossing count is at least $J(S-P\mu^2)\ge SJ(1-\mu^2/9)=S\theta n_0n_1$.

Thus the sparsity on no-instances is at least $S\theta/(1+2^{-96})>(1+2^{-80})b'$. All scalar comparisons use exact rational arithmetic. The gadgets, matchings and thresholds are computable in polynomial time. The field and mixture parameters are fixed, the alphabet is fixed, and both graph orders are polynomial in the explicit list and number of variables.

## Evidence and scope

Run `python3 -B constants.py` and compare [constants.log](constants.log). It checks the exact coefficient cancellation, thresholds and cost profiles, all 2,048 shift identities on three-bit sign tables and 8,192 grouped repeated-point examples over the binary field. These small examples test the identities. The general Fourier and graph arguments are written proofs, with the original PCP theorem as input. No priority claim or full Lean formalization is made.
