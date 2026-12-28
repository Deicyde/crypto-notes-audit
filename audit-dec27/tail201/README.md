# Note 201 · Is the optimum genuinely finite?

**Yes.** At every length and every distance threshold, a single pair of nonnegative integer vectors with a common scale certifies the exact optimum against **all real** competitors. The vectors together use $O((N+1)^3)$ bits. The bounded integer search gives the same value as [Lean's supremum][defs], hence exactly the same sequence in [Theorem 1.1 and the exponential comparison][stat]. This is a check of finding 4, with no new defect in the [numbered theorems][paper].

The [earlier review](../../v1-audit/201/Review201.md) proved equality of attainable objective sets in Lean and gave a compactness argument for a maximum. Here we give a finite alternative with a size bound and matching lower and upper certificates. This is separate from [integer *pair counts*](../../v1-audit/201/Counts.md) and [sampling](../hist201/README.md). The scale of a certificate need not be the size of any code.

## What the extra coordinates do

Fix $N$ and put $D=\{1\le w\le N:w\ge\delta N\}$. For this fixed length, the threshold enters only through this finite set. This does not require deciding comparisons from a numerical approximation to an arbitrary real $\delta$.

By [the exact definitions][defs] and [vanishing of high dual coefficients][zero], the feasible region with the distance requirement is a product. Its first factor is the paper's finite feasible region. A coordinate $w>N$ has factor $\{0\}$ if $w<\delta N$ and $[0,\infty)$ otherwise. The latter case covers the entire tail for the distances in the two theorems. The objective ignores every tail factor. Hence even the maximizers allow unbounded tails. A point is extreme precisely when its finite part is a vertex and all tail entries vanish. Indeed any positive tail entry can be perturbed in both directions, whereas a zero entry forces both endpoints of a feasible midpoint decomposition to vanish there.

## A pair of exact certificates

Write $K_{jw}=[t^j]\,(1+t)^{N-w}(1-t)^w$, $h_j=K_{j0}=\binom Nj$ and $V=2^N$. [The paper's transform][lp] has positive denominator since the zeroth entry is one. Clearing it leaves linear inequalities. For vectors $P,Q$ indexed by $0,\ldots,N$, test

* $P,Q\ge0$, $P_0=Q_0=q>0$ and $P_w=0$ outside $\{0\}\cup D$.
* $(KP)_j\ge0$ for $1\le j\le N$ and $(K^TQ)_w\le0$ for $w\in D$.
* $\sum_w P_w=\sum_j h_jQ_j$.

The first vector gives the feasible histogram $P/q$. The second gives an upper bound $\sum_j h_j Q_j/q$. Indeed, for every finite feasible real $A$,
$$
 q\sum_w A_w\ \le\ Q^T K A\ \le\ \sum_j h_j Q_j.
$$
Here $K_{0w}=1$ and $A_0=1$. The last test gives equality of the lower and upper bounds. The multiplier vector $Q$ serves a different role from the paper's dual sequence $KA/|A|$.

## Why a pair always exists

Use variables $x_w=A_w$ on $D$. The inequalities have inward normals given by the coordinate vectors and rows $K_{j,D}$ for $j>0$, with constants zero and $h_j$ respectively. The all-zero $x$ works. Summing the nonnegative components of $KA$ gives $V$ by evaluating at $t=1$, so $1+\sum x_w\le V$.

From any feasible point whose active normals do not span, take a nonzero direction perpendicular to them, choosing the sign that does not decrease the objective. Go to the first new constraint that becomes tight. The box bound ensures there is one. The rank of the active normals increases, so this ends at a vertex with at least the original value. There are finitely many full-rank choices, hence a largest vertex value.

At an optimal vertex the negative objective vector $-\mathbf1$ is a nonnegative combination of independent active normals. Here is an elementary justification, including degeneracy.

1. In the cone of active normals any dependent positive support can be reduced by subtracting a multiple of a dependence until the first coefficient vanishes. Reverse the dependence's sign if necessary.
2. A nearest cone point to $y=-\mathbf1$ exists. For each independent subset, including the empty one, keep the orthogonal projection of $y$ onto its span if the coefficients are nonnegative. These finitely many candidates suffice. Starting from any independent positive combination, move toward that projection. If a coefficient would become negative, stop at the first zero and repeat on the smaller support. Distance never increases.
3. For a nearest point $v$, the residual $u=y-v$ has $u\cdot v=0$ by scaling and $u\cdot g\le0$ for each active normal $g$ by adding small positive multiples of $g$. If $u\ne0$, direction $-u$ respects every active constraint and increases the objective by $\|u\|^2$ per unit step. A sufficiently small step also respects the finitely many inactive constraints. This contradicts optimality.

Extend the independent support to an active basis with zero multipliers on the added rows. Let $J$ index its transform rows and let $W\subseteq D$ omit just the weights whose coordinate normals occur in that basis. Then $|J|=|W|=r$ and $H=K_{J,W}$ is invertible. Writing $z$ for the multipliers on $J$, we have
$$
 H x_W=-h_J,\qquad H^Tz=-\mathbf1.
$$
All other $x$ vanish. The other transform multipliers are zero. The coordinate multipliers give $1+\sum_{j\in J} z_j K_{jw}\le0$ on $D\setminus W$. The two displayed equations give $\sum_{w\in W}x_w=\sum_{j\in J}h_jz_j$. Thus the desired vectors before clearing denominators have positive-index parts $x,z$ and zeroth entries one.

By Cramer's rule the common denominator and all nonzero numerators can be taken as absolute values of $r$-rowed minors of $K$. Replacing a column uses column zero and replacing a row uses row zero, up to sign. The empty determinant is one. This construction works with zero basic variables as well.

## A bound on certificate size

Every $r$-rowed minor is divisible by $2^{r(r-1)/2}$. Indeed,
$$
 K_{jw}=\sum_{i=0}^{j}\binom{N-i}{j-i}(-2)^i\binom wi
$$
by expanding $((1+t)-2t)^w(1+t)^{N-w}$. In the determinant expansion through this factorization, repeated intermediate indices give zero, and the sum of $r$ distinct nonnegative indices is at least $r(r-1)/2$.

For any equally sized index sets $I,L$, put $t=\min(r,N+1-r)$. We claim
$$
 \frac{|\det K_{I,L}|}{2^{r(r-1)/2}}\le 2^{t(2N+1-t)/2}.
$$
To see this, $K\operatorname{diag}(h)K^T=V\operatorname{diag}(h)$ by summing the products of generating polynomials with weights $h_w$. The bivariate sum is $((1+a)(1+b)+(1-a)(1-b))^N=V(1+ab)^N$. Thus the matrix with entries $K_{jw}\sqrt{h_w/(Vh_j)}$ is orthogonal. Every square subdeterminant has magnitude at most one by the row norm bound. Consequently
$$
 |\det K_{I,L}|^2\le V^r\prod_{i\in I}h_i\bigg/\prod_{l\in L}h_l\le V^{r+t},
$$
since after cancellation at most $t$ factors remain in each product and $1\le h_i\le V$. Now $N(r+t)-r(r-1)=t(2N+1-t)$, as claimed.

Cancel the same power of two in both vectors and their scale. With $s=\lfloor(N+1)/2\rfloor$, every remaining entry is at most $2^{s(2N+1-s)/2}$ by monotonicity for $0\le t\le s$. This finite search preserves the optimum exactly. If the optimum exceeds one, convex combinations with the singleton histogram give a continuum of smaller real values that the finite search cannot preserve. Zero extension supplies a maximizer of the original supremum, and the product description gives all its possible tails. [Theorem 1.2][gap] itself quantifies over actual codes and the curve. It has no supremum to replace.

## Reproduction and limits

Run `sh audit-dec27/tail201/replay.sh` from the audit root with Lean 4.34.1 and Python 3.10 or later.

* [Certificate.lean](Certificate.lean) checks the exact gap identity and the certificate implication for arbitrary finite integer matrices in this format, allowing each competing rational histogram its own positive scale. It expands the generating polynomials at $N=9$, $\delta=1/3$, and verifies optimum $128/3$ by kernel computation and the general inequality. The only free variables represent permitted positive weights. The script compares [seven axiom reports](expected.log).
* [check.py](check.py) verifies the factorization and all 17,576 square minors through $N=7$, including empty minors. An exact simplex calculation produces 231 pairs of witnesses for every possible allowed suffix at $0\le N\le20$. A separate polynomial expansion verifies each pair and its size bound directly, including 96 nonintegral optima. See the [output](check.log).
* The application to all real competitors, the basis existence and size argument, the tail characterization and the transfer to the pinned declarations are written proofs. No upstream analytic proof was rebuilt. This test gives no new estimate for the asymptotic margin.

[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Definitions.lean#L20-L37
[stat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Statements.lean#L42-L54
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/intro.tex#L49-L59
[lp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/intro.tex#L16-L28
[zero]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Program/Basic.lean#L69-L72
[gap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Main.lean#L47-L77
