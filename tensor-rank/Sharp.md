# Note 211 · Sharp conditional bounds for the actual sweep

**Both findings have sharp answers even after averaging over the authors' entire experiment.** The optimal coefficient in their two stage bounds is the [grid coefficient](Grid.md). The largest possible entropy increase from hiding the later polynomial coefficients can also be computed exactly for each stage, per unit of expected stage rank. The entropy losses can be made nearly maximal **at every eligible stage simultaneously**. In particular, as $d$ grows the worst total jet entropy increase divided by analytic rank tends to exactly $1/32$. Section 6 states the quantifiers. The extremizers for the lower bounds and for the information losses use different dimensions of the same construction.

Use [the paper's original choices](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L14-L50), $d\ge1$, $Q\ge4^{(d+1)^2}$ and $s=2^d$. Fix the field, $d$ and a stage $i$. Write
$$
B=B_i,\quad \delta=\sum_{j>i}(B_j-1),\quad D=B^d,\quad T=(B+\delta)^d,\quad C=T/D .
$$
Here $B+\delta\le Q$. Let $n$ be the dimension of argument $i$, $\rho$ its expected stage rank, and $p,\widehat p$ its point and jet. The [full and recorded conditioning](Sweep.md) are $Y=(u,\alpha,f_{>i})$ and $Z=(u,\widehat p_{>i})$.

Each entry below is a **supremum over finite-dimensional multilinear maps with $\rho>0$**. Entropies are in field elements.

| Quantity, divided by $\rho$ | Point $X=p$, $b=1$ | Jet $X=\widehat p$, $b=s$ |
|---|---:|---:|
| $n-H(X\mid Y)/b$ | $C$ | $C$ |
| $n-H(X\mid Z)/b$ | $C$ | $C$ |
| $(H(X\mid Z)-H(X\mid Y))/b$ if $i\le d-2$ | $C-1$ | $C-1$ |
| Same difference if $i\ge d-1$ | $0$ | $0$ |

At $i=d$ the stage matrix is constant, so ordinary uniform linear algebra gives the first two rows with $C=1$. At the last two steps the conditioning differences vanish by [translation invariance](Sweep.md). For the other steps we will approach the displayed numbers, with $\rho$ and analytic rank both tending to infinity and their ratio tending to one. Sections 2–5 first treat one stage at a time.

## 1. The upper bounds

The [grid lemma](Grid.md) gives $H(X\mid Y)\ge b(n-C\rho)$. Dropping information gives $H(X\mid Z)\ge H(X\mid Y)$. Conversely $Z$ determines the later jet matrix. If its constant term has rank $h$, choose an invertible $h$-rowed minor there. It remains invertible in the jet algebra because the ideal of positive-degree terms is nilpotent. Thus $n-h$ coordinates determine the remaining ones in a solution, both for points and jets. Once the point is known, only $s-1$ coefficients per free coordinate remain. Consequently
$$
H(X\mid Z)\le b(n-\rho),\qquad
H(\widehat p\mid Z)\le H(p\mid Z)+(s-1)(n-\rho).
$$
These inequalities prove all the required upper bounds.

## 2. A random polynomial matrix

Let $V_b$ be the space of polynomials in $d$ variables of degree below $b$ in each variable. For a subspace $W\le V_B$ of dimension $v$, write $V_{\delta+1}W$ for the span of products. Then
$$
\dim(V_{\delta+1}W)\ge Cv.
$$
Choose a basis with distinct leading monomials in a monomial order. The exponents form a set $S$ of size $v$ in the side-$B$ box. Leading exponents of the products cover $S+\{0,\ldots,\delta\}^d$. Expanding one axis at a time increases the number of points by a factor at least $(B+\delta)/B$. Every nonempty fiber along the next axis, of size $a\le B$, grows to at least $a+\delta$ points by shifting its largest element. Distinct leading monomials give independent polynomials.

Take an $m$-by-$n'$ matrix $L'$ of independent uniform entries in $V_{\delta+1}$. Let $\mathcal N$ be its kernel on $(V_B)^{n'}$. If the coordinates of a given vector span $W$, a random row times that vector is uniform in $V_{\delta+1}W$. There are at most $Q^{n'v}$ such vectors. Hence the expected number of kernel vectors spanning $W$ is at most
$$
Q^{(n'-mC)v}.
$$
The number $K$ of subspaces of $V_B$ is fixed throughout the dimension limit.

## 3. Realizing that distribution in the genuine experiment

Suppose $i<d$. For an integer $t$ tending to infinity use
$$
m=t^2D,\qquad n=t^2T\pm t .
$$
Take output dimension $m$ and dimension $n$ in slot $i$. Give every slot other than $i,i+1$ dimension $m^2$. Slot $i+1$ is the full vector space of multilinear maps from the other slots to the output. Define $F$ by evaluating that map on the other inputs. This is a **fixed** $d$-linear map for each choice of dimensions. The paper permits [arbitrary dimensions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/prelim.tex#L3-L10). In [Lean's padded presentation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/README.md#L65-L66), unused entries are independent uniform free coordinates at every step. They add their full share to the entropies and cancel against the dimension increase. They do not change the displayed ratios.

Since $\delta>0$, $n-m$ grows proportionally to $m$. For independent uniform inputs, evaluation is uniform in the output whenever the arguments outside the map slot are all nonzero. Thus $\Pr(F=0)=Q^{-m}(1+o(1))$ and the analytic rank is $m+o(1)$. In particular, at the uniform starting zero the chance that some $u_j$ with $j\le i$ vanishes is at most $Q^m\sum_{j\le i}Q^{-\dim V_j^{\rm in}}$, where $V_j^{\rm in}$ denotes input space $j$. This decays exponentially in $m$.

Call a history through slots $j>i+1$ good if these starting vectors are nonzero and each later vector $f_j$, $j>i+1$, has coordinates spanning all of $V_{B_j}$. The latter condition holds with high probability even after conditioning on any history before sampling $f_j$. The [polynomial equations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L35-L39) have codimension at most $m(B_j+\delta_j)^d$, with $\delta_j=\sum_{\ell>j}(B_\ell-1)$. For a fixed nonzero linear functional on $V_{B_j}$, vanishing on all $m^2$ coordinates would cost $m^2$ equations before conditioning. The failure probability is thus at most
$$
Q^{B_j^d-m^2+m(B_j+\delta_j)^d}
$$
by a union bound over functionals. In particular the total bad probability times $n$ tends to zero.

Fix a good history and $\alpha$. Translate all polynomial variables so evaluation is at zero. In slot $i$ take a basis starting with $u_i$. The next sampled map $f_{i+1}$ is a polynomial array. Its only constraint is that evaluation on $u_{\le i}$ and $f_{>i+1}$ vanishes identically. This restricts just the first column in the chosen basis. Thus the stage-$i$ matrix has a zero first column and **$n'=n-1$ independent uniform remaining columns** as in Section 2. Indeed evaluation against the earlier nonzero vectors is onto, and the later coordinate lists span their polynomial boxes. Their products with $V_{B_{i+1}}$ span $V_{\delta+1}$ by splitting the exponent of each monomial across the available degrees. Uniformity follows from applying this surjective linear map to independent uniform array entries.

At zero the remaining matrix has full row rank except with probability at most $Q^{m-n'}$ by a union bound over nonzero row combinations. Consequently $\rho=m+o(1)$. The sampled $f_i$ is a uniform free first coordinate together with a uniform vector in $\mathcal N$.

All matrix moments and failure estimates in Sections 4 and 5 are conditional on a **fixed good history and $\alpha$**, before revealing the array jet unless stated otherwise. The bounds are uniform over these histories. We account for bad histories using the trivial entropy bound $sn$ times their probability, without bounding their kernel cardinalities.

## 4. Minus sign · optimality of the two lower bounds

Here $n'-mC=-t-1$. Summing the expectation in Section 2 over the nonzero subspaces, $\mathcal N$ contains a nonzero vector with probability at most $KQ^{-t-1}$. Except with vanishing probability, the entire sampled vector $f_i$ is a polynomial multiple of $u_i$. This direction is known from $Z$. Revealing one additional bit for the exceptional event bounds the conditional jet entropy by $s+\log_Q2$ plus the exceptional probability times $sn$. This is $O(1)$, as is the point entropy. Since $n/\rho\to C$, the first two rows of the table are sharp.

## 5. Plus sign · optimality of both information losses

Suppose $i\le d-2$, so $B_{i+1}\ge3$. Now $n'-mC=t-1$. Section 2 gives $\mathbb E|\mathcal N|\le KQ^{(t-1)D}$. By concavity of the logarithm, the expected dimension is at most $(t-1)D+\log_Q K$. Including the first coordinate and bad histories gives $H(\widehat p\mid Y)=O(t)=o(m)$, also bounding the point entropy.

Every matrix satisfies $\dim\mathcal N\ge n'D-mT=(t-1)D$. Summing Section 2 over proper subspaces and dividing by this deterministic minimum **cardinality** $Q^{(t-1)D}$ shows that the sampled last $n'$ coordinates of $f_i$ span $V_B$ except with probability at most $KQ^{-(t-1)}$. Call the spanning event $E$.

To lower-bound the recorded entropy, condition on more than $Z$. Give the starting point, $\alpha$, the complete polynomials for slots $j>i+1$ and the jet of the array $f_{i+1}$. Denote this information by $Z'$. It determines whether the history is good. For fixed good $Z'$, the hidden part of every remaining matrix entry is uniform over the subspace of $V_{\delta+1}$ spanned by **all nonsquare-free monomials**, independently across entries. In fact the unrevealed terms of the unrestricted array columns are exactly uniform on those monomials of $V_{B_{i+1}}$. Their products with the later coordinate lists span the required space. In splitting any nonsquare-free exponent, put at least two units of one such exponent into the array factor. This is possible because $B_{i+1}\ge3$.

Fix a candidate $v\in(V_B)^{n'}$ spanning $V_B$. The hidden products in each row of $L'v$ then span all nonsquare-free monomials of $V_{B+\delta}$ by the same exponent splitting, now using $\delta\ge2$. There are $T-s$ of them. Therefore
$$
\Pr(L'v=0\mid Z')\le Q^{-m(T-s)}.
$$
When $v$ solves these equations, its conditional selection probability given the matrix is at most $Q^{-(n'D-mT)}$. A specified jet of $v$ has $Q^{n'(D-s)}$ possible lifts. Multiplying the three bounds shows that any particular jet together with $E$ has conditional probability at most
$$
Q^{n'(D-s)}Q^{-m(T-s)}Q^{-(n'D-mT)}=Q^{-s(n'-m)} .
$$

If $P=\Pr(E\mid Z')>0$, the entropy of this jet given $Z',E$ is at least $s(n'-m)+\log_Q P$. Multiply by $P$, average over good histories and discard the other nonnegative contributions. Conditioning on $E$ can only decrease entropy on average, $P\log_Q P$ is bounded below, and $\Pr(E\text{ and good})\to1$. Since the original jet determines its projection in the chosen basis given $u$, we obtain
$$
H(\widehat p\mid Z)\ge s(n-m)-o(m).
$$
Section 1 gives $H(p\mid Z)\ge n-m-o(m)$ as well. Together with the full-conditioning bounds and $\rho=m+o(1)$, this proves the two optimal losses in the table.

## 6. A sharp total asymptotic for the paper's schedule

Return to all stages in the **same** experiment. Write $\Delta_i^{\rm pt}$ and $\Delta_i^{\rm jet}$ for the two unscaled entropy increases, $r$ for analytic rank, and set $R=32d^2s$, the [original degree ratio](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Degrees.lean#L11-L18). For each $d\ge3$ and each admissible field $Q\ge4^{(d+1)^2}$ take the supremum over all finite-dimensional maps with $r>0$. **Each** of
$$
\sup_F \frac{\sum_i\Delta_i^{\rm jet}}{r}
\quad\text{and}\quad
\sup_F \frac{s\sum_i\Delta_i^{\rm pt}}{r}
$$
lies in the interval
$$
\boxed{\left[A,\ \left(1+\frac{1}{2R}\right)^d A\right]},
\qquad
A=s\sum_{i=1}^{d-2}(C_i-1),\quad C_i=(1+\delta_i/B_i)^d .
$$
In particular, the left endpoint is at least $(1-2/d)/32$ and the right endpoint at most $s/(32s-1)$. Hence both suprema tend to $1/32$ as $d\to\infty$, uniformly in the admissible field. The dimensions in the lower bound may grow arbitrarily quickly.

For these numerical comparisons, $\delta_i\ge B_{i+1}$ for $i\le d-2$, since $B_d-1=1$ compensates for the subtraction at $i+1$. Thus $A\ge sd(d-2)/R$. Also $C_i\le\lambda=(1-1/R)^{-d}$ as in [the unchanged cutoffs calculation](Exponent.md), and $C_{d-1}=(1+1/(2R))^d$. By the binomial expansion and Bernoulli's inequality,
$$
C_{d-1}A\le s\lambda(d-2)(\lambda-1)
\le s(\lambda^d-1)\le s/(32s-1)<1 .
$$

For the upper bound let $\varphi_i$ be the [paper's entropy shortfall](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L54-L64) of $(u_{\le i},p_{>i})$ and put
$$
e_i=n_i-\rho_i-H(p_i\mid Z_i).
$$
Section 1 gives $0\le e_i\le(C_i-1)\rho_i$. Since $Z_i$ determines $(u_{<i},p_{>i})$, the paper's chain rule gives $\varphi_{i-1}\le\varphi_i+e_i$ and $\rho_i\le\varphi_i$. In particular $\varphi_{d-2}\le C_{d-1}r$ since $\varphi_d=r$ and $e_d=0$.

The point estimate in Section 1 gives $s\Delta_i^{\rm pt}\le s(C_i-1)\rho_i-se_i$. Its second entropy inequality also gives $\Delta_i^{\rm jet}\le s(C_i-1)\rho_i-e_i$. The last two stages contribute zero to either loss. Write $E=\sum_{i\le d-2}e_i$, so $\rho_i\le\varphi_{d-2}+E$ for $i\le d-2$. It follows that
$$
\sum_i\max\{\Delta_i^{\rm jet},s\Delta_i^{\rm pt}\}
\le A(\varphi_{d-2}+E)-E\le AC_{d-1}r .
$$
Thus the upper bound even allows a different choice of loss at each stage.

For the lower bound, put the map array in slot $d-1$ and evaluate it on all other arguments. Set
$$
m=t^2B_1^d,\qquad n_d=m^2,\qquad n_i=m C_i+t\quad(1\le i\le d-2).
$$
All dimensions are integers because $B_i\mid B_1$. At each fixed $d,Q$, all $C_i>1$ for $i\le d-2$. The starting calculation of Section 3 still gives $r=m+o(1)$ and all $u_i$ outside the array slot nonzero with probability tending to one exponentially in $m$.

Here is why one array can serve all these stages. Fix $i\le d-2$ and take a basis starting with $u_i$ whenever $u_i\ne0$. When sampling the array $f_{d-1}$, only its restriction to $u_i$ is constrained. Every intervening sample $f_j$ with $i<j<d-1$ uses $u_i$ in that argument by [the exact stage rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L23-L30). Its distribution depends on the array only through this same restriction. Thus we can condition on $u,\alpha$, all later polynomials except the array, and the restriction of the array to $u_i$. The complementary array columns are **still independent uniform**. This follows by multiplying the successive conditional probabilities, none of which depends on those columns. Revealing the array jet afterwards leaves the nonsquare-free coefficients uniform as in Section 5. The first column of $L_i$ is zero because $f_{i+1}$ solves its stage equation with $u_i$ in the preceding slot.

Suppose that all later vector lists other than the array span their polynomial boxes. Contraction of the free array columns uses these lists and the nonzero earlier vectors. The two product-space surjections from Sections 3 and 5 still hold. The array now contributes $V_{B_{d-1}}$, with $B_{d-1}\ge3$, and the combined degree capacity is still $\delta_i$. Each of the other factors contributes a full box, so a repeated exponent can again be assigned to the array. The matrix argument in Section 5 therefore applies with $n_i-1-m C_i=t-1$.

The spanning assumption follows by descending induction. The last vector spans except with exponentially small probability by the $m^2$ argument in Section 3. At each earlier nonarray stage, conditional on the preceding good history just specified and **before revealing the array jet**, Section 5 shows failure probability at most $K_i Q^{-(t-1)}$, with $K_i$ the number of subspaces of $V_{B_i}$. Spanning by the projected coordinates suffices for spanning by all coordinates. Induct over the finitely many stages. The resulting bad probabilities times $m$ tend to zero. No independence between the different stages' good events is required.

We thus have $\rho_i=m+o(1)$ and both $\Delta_i^{\rm jet}/r$ and $s\Delta_i^{\rm pt}/r$ tending to $s(C_i-1)$ for every $i\le d-2$ simultaneously, as $t\to\infty$ at fixed $d,Q$. Summing gives $A$ for each limit and proves the lower bounds.

## Scope and checks

The maximum is in the sense of a supremum. The spaces can be extremely large. These results use the uniform sampler throughout and preserve the main theorem. Run `python3 -B sharp.py` and compare [sharp.log](sharp.log). The [finite checks](sharp.py) test the product-space inequality, the conditional counting argument, the monomial splitting, the intervening-stage conditioning and the numerical bounds in Section 6. They do not simulate the asymptotic construction at the paper's dimensions.
