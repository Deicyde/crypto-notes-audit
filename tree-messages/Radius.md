# Note 216 · A lower bound for exact covariance matching

See the [sharper construction](Narrow.md) for the final upper bound of 858 and the corresponding sufficient graph order. The larger radius below describes the first construction.

**The radius of the input field must be at least 819** if we want to reproduce all 484 covariances used by [the finite construction](Covariance.md). Its radius of 1,694 is consequently within a factor of 2.07 of the least possible for this requirement. The lower bound allows nonlinear functions of independent inputs. It applies to the field before the 241 message updates. Matching the two endpoint colors alone is a weaker objective to which this argument does not apply.

In fact the obstruction is purely about covariance. Consider a square-integrable real field on the cubic tree whose covariance depends only on the distance $d$. Suppose the values at $d=0,\ldots,483$ are those of the [ideal pre-label field](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L14-L41),

$$
K_d=(d+3)\beta^d+\tfrac1{64}\mathbf1_{d=0},\qquad
r=\sqrt{4087/4096},\qquad\beta=r/\sqrt2.
$$

Then at some distance **greater than 1,636** the covariance is nonzero. In the [paper's locality model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L8-L12), vertices more than twice the radius apart depend on disjoint sets of independent variables, which gives the claimed radius obstruction.

## A finite integration formula

Use Section 2 of [Covariance.md](Covariance.md) for tree adjacency $A$, $X=A/(2\sqrt2)$, the basis $B_d$, its orthogonality measure $\mu$, and the continuous function $S$ that gives the desired moments. Suppose all covariances vanish past 1,636. The covariance matrix is then $Q(X)$ for some polynomial $Q$ of degree at most 1,636, since the distance matrices are $2^{d/2}B_d(X)$. Thus

$$
\int p Q\,d\mu=\int p S\,d\mu\qquad(\deg p\le483).
$$

Also $Q\ge0$ on $[-1,1]$. Indeed, for each polynomial $f$ we have $\int f^2Q\,d\mu\ge0$ by applying the positive semidefinite covariance matrix to the finitely supported vector $f(X)\mathbf1_{\{o\}}$. If $Q$ were negative on an open subinterval, approximate a nonzero continuous function supported there uniformly by polynomials. The measure is positive on every such interval, so the limit would contradict the integral inequality.

Let $L=1060$. The $L$ roots of $B_L$ are distinct and in $(-1,1)$. Otherwise multiplying $B_L$ by the product of the linear factors at its interior sign changes would give an integrand of constant sign and nonzero integral, contradicting orthogonality to all degrees below $L$. For any polynomial $g$ of degree at most $2L-1$, divide by $B_L$. The quotient term integrates to zero by orthogonality and the remainder is determined by its values at the roots. Thus

$$
\int g\,d\mu=\sum_{i=1}^L w_i g(t_i)
$$

at the roots $t_i$ with fixed positive weights $w_i$. For positivity apply the formula to the square of the degree-$(L-1)$ polynomial that is one at $t_i$ and zero at every other root.

Every root is strictly below $\cos(\pi/(L+3))$. Indeed, at $t=\cos\theta$ with $0<\theta\le\pi/(L+3)$,

$$
2\sin\theta\,B_L(\cos\theta)
=\sin(L\theta)\cos\theta+3\cos(L\theta)\sin\theta.
$$

The right side is a positive multiple of $\sin(L\theta+\arctan(3\tan\theta))$, positive here since $0<\arctan(3\tan\theta)<3\theta$. The last inequality follows by differentiating in this small interval.

## A single test polynomial

Put $m=241$. In the Chebyshev basis $T_j(\cos\theta)=\cos(j\theta)$ take

$$
f(t)=\sum_{j=0}^m c_jT_j(t),\qquad
c_j=(5m^2-j^2)\begin{cases}3&j=0,\\4&j=m,\\6&0<j<m.\end{cases}
$$

Since $2m+1=483$, the weighted mean below agrees for $S$ and $Q$. Since $1636+2m+1=2119=2L-1$, both integrals involving $Q$ can be evaluated by the finite formula. Nonnegativity gives

$$
\frac{\int t f^2 S\,d\mu}{\int f^2 S\,d\mu}
=\frac{\sum_i t_i w_i f(t_i)^2 Q(t_i)}{\sum_i w_i f(t_i)^2 Q(t_i)}
<\cos(\pi/1063).
$$

But the left side exceeds $\cos(\pi/1063)$ by more than $4\cdot10^{-9}$. Here is the full arithmetic prescription. Let $u_j=\int U_j S\,d\mu$. From $B_j=U_j-U_{j-2}/2$ for $j\ge2$, and $\int B_j^2\,d\mu=3/2$ for $j\ge1$ by counting vertices of the distance-$j$ sphere,

$$
u_0=3+1/64,\qquad u_1=6r,\qquad u_j=\tfrac32(j+3)r^j+u_{j-2}/2\quad(j\ge2).
$$

The $T_j$ moments are $u_0,u_1/2$ and $(u_j-u_{j-2})/2$ thereafter. Expand the two products by $2T_iT_j=T_{i+j}+T_{|i-j|}$. All moments of even index are rational, and those of odd index are rational multiples of $r$. Bounding $r$ above and below by adjacent multiples of $10^{-20}$ gives a positive denominator and a ratio between $0.999995637$ and $0.999995639$. Compare with $1-x^2/2+x^4/24$ for $x=(333/106)/1063$, an upper bound on the cosine because $333/106<\pi$. This is the contradiction.

## Reproduction and limits

Run **python3 -B radius.py** and compare [radius.log](radius.log). [The script](radius.py) checks the moment ratio and strict comparison by rational arithmetic and a single integer square root. The general quadrature and locality arguments are written proofs. The test polynomial is an explicit witness. No claim of sharpness of the number 819 or lower bound on graph order follows.
