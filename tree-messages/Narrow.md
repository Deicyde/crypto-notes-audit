# Note 216 · Matching the ideal field within 5% of the necessary radius

**Written extension.** A local Gaussian field of radius **858** suffices to match every prescribed covariance through distance 483. [The obstruction](Radius.md) gives a lower bound of **819** for any such isotropic field obtained from independent local inputs. Hence the upper bound is within 5% of the minimum for this particular matching requirement.

After the [paper's 241 message updates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L26-L41), the resulting radius-1,099 rule has the exact ideal endpoint law. In particular, **every cubic multigraph with $N\ge 2^{1130}$ vertices admits a bisection cutting at most $0.1202 N$ edges**. The only numerical probability inputs are the two [ideal same-color bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run.lean#L73-L77). This reduces the sufficient order in [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L9-L19). The lower bound of 819 says nothing about necessary graph order or the radius of a rule that only has to meet the cut and bias targets.

This argument replaces Section 3 of [Covariance.md](Covariance.md). The key change is to use second-kind Chebyshev polynomials. Multiplying by $\sin^2\theta$ in the tree integration formula cancels their sine denominator, so we can match all the same moments with a lower degree.

## 1. Interpolation and moments

Keep $r,\sigma,N(t),D(t),g(t),c,\delta,x_0,s$ from that proof. In particular

$$
r^2=4087/4096,\qquad x_0=(r+r^{-1})/2,\qquad
c=N(x_0)/g(x_0),\qquad
\delta=\frac{r^{-1}-r}2\,\frac{(N/g)'(x_0)}{c}.
$$

Take $F(z)=\sum_e a_e z^e$, with even exponents from 486 through 1,718. The 28 entries in [narrow.py](narrow.py) are integers in trillionths. Use them as given except at $e=486,778,1262,1718$, where the coefficients are determined by the four equations

$$
F(r)=rF'(r)=0,\quad F(1/r)=r^{-2}-1,\quad
F'(1/r)/r=(r^{-2}-1)\delta+2r^{-2}.
$$

The system has rational entries and four nonzero elimination pivots. The script solves it exactly and checks all four equations. Define

$$
P(t)=\sum_e a_e U_{e-2}(t),\qquad
Q(t)=\sigma^2+\frac{N(t)-c\,g(t)P(t)}{D(t)^2}.
$$

With $t=(z+z^{-1})/2$ the identity
$$
P(t)=\frac{F(z)-z^2F(1/z)}{z^2-1}
$$
follows from the formula for $U_{e-2}$. At $z=1/r$ the interpolation equations therefore give $P(x_0)=1$ and $P'(x_0)=(N/g)'(x_0)/c$. This removes the double pole. In particular $Q$ is a polynomial of degree 1,716.

For $z=e^{i\theta}$, consider $\sin^2\theta\,P(\cos\theta)/D(\cos\theta)^2$. The part involving $F(z)$ is

$$
-\frac{1-z^{-2}}4\frac{F(z)}{D^2}
=-\frac{z^2-1}{4(1-rz)^2}\frac{F(z)}{(z-r)^2}.
$$

The last quotient is a polynomial divisible by $z^{486}$. Hence this part starts at frequency 486 in an absolutely convergent expansion. The other part is its complex conjugate. After cancellation of $g$ against the tree measure, the cosine tests $B_d$ have degree at most 483. All required covariance moments agree with the ideal ones.

## 2. A sufficient bound on the unit interval

Use the notation $H(t)=(N(t)+\sigma^2D(t)^2)/(c\,g(t))$. The same positive quadratic from [the first construction](Covariance.md) gives $H(t)>0.84$ for $|t|\le1$. There is a second useful bound for $0\le t\le1$,

$$
H(t)\ge\frac{N(t)}{cg(t)}>0.999-8(1-t).
$$

To check it, write $y=1-t$, so $g=1+16y-8y^2$. In $N-cg(0.999-8y)$ replace $-64cy^3$ by $-64cy^2$ for a lower bound. The resulting quadratic still has positive leading coefficient and negative discriminant, even with the outward bounds $0.9989007<r<0.9989008$ used on its constant and linear terms.

Write $t=\cos\theta$ for $0\le\theta\le\pi/2$. It suffices to prove
$$
P(\cos\theta)\le E(\theta)=\max(0.84,\ 0.999-4\theta^2).
$$
Indeed $1-\cos\theta\le\theta^2/2$. Negative $t$ is then immediate since $P$ and $g$ are even, and both $N$ and $D^2$ are no smaller at $-t$ than at $t$ for $0\le t\le1$.

The coefficients satisfy $\sum_e|a_e|<0.301$. For $\theta\ge0.38$ in this range the sine formula for $U_{e-2}$ gives $P\le0.301/\sin(0.38)<0.84$. It remains to check the short interval $[0,0.38]$.

## 3. Exact certification between the samples

Let $\bar P$ use all 28 coefficients as listed before the four corrections. The check gives $\sum_e(e-1)|a_e-\bar a_e|<10^{-6}$, a uniform bound on $|P-\bar P|$ on $[-1,1]$. The cosine polynomial $\bar P(\cos\theta)$ has second derivative of absolute value less than $2\cdot10^8$. To see this, expand each $U_{e-2}$ as a sum of exponentials with frequencies $-(e-2),-(e-4),\ldots,e-2$. The sum of the squared frequencies is $(e-1)((e-1)^2-1)/3$. The script weights these by $|\bar a_e|$ and sums.

The [integer check](narrow.py) evaluates $\bar P(\cos\theta)$ on the 38,001 points $\theta=i/10^5$ through $0.38$ and verifies an upper bound $E(\theta)-0.005$ for the computed values. Here is the complete error budget.

* At zero use $U_{e-2}(1)=e-1$. Elsewhere use $\sin((e-1)\theta)/\sin\theta$. With fixed denominator $L=10^{30}$ the complex rotations for each increment $j/10^5$ ($j=1$ or $e-1$) use Taylor polynomials through degree 15. The remainder per coordinate is below $1/L$ by $(j/10^5)^{16}/16!<1/L$. Rounding both coordinates gives complex error below $3/L$.
* Iterate the rotations from one, rounding each new coordinate down to the same grid. At step $i$ the complex error is at most $10i/L$. Indeed the prior approximate norm is below two by induction, the exact rotation preserves distances, and one multiplication adds at most $(2\cdot3+\sqrt2)/L$ error. Thus every sine error is below $10^{-23}$. Both positive denominators exceed $10^{-6}$ and both numerator magnitudes are below two. The quotient error is at most $10^{-23}(10^6+2\cdot10^{12})<10^{-10}$. The sum of the absolute rounded coefficients is below one, so the same error bound holds for the samples.
* Linear interpolation of the true rounded polynomial between adjacent samples incurs error below $(2\cdot10^8)/(8\cdot10^{10})=0.0025$ by the second derivative bound. The interpolated envelope differs from $E$ by at most $4/10^5$ since $E$ is 4-Lipschitz on this interval. These errors, the sine calculation error and the $10^{-6}$ coefficient correction sum to less than the tested margin of $0.005$.

This verifies positivity of $Q$ on the entire unit interval.

## 4. Beyond the unit interval and back to graphs

The last remaining condition in the construction is positivity up to $s=3/(2\sqrt2)$. For $k\le n$ one has
$$
U_n^{(k)}(1)=(n+1)\frac{\prod_{j=1}^k((n+1)^2-j^2)}{(2k+1)!!},
$$
by differentiating $(1-t^2)U_n''-3tU_n'+n(n+2)U_n=0$ successively at one. Higher derivatives vanish. Therefore for $3\le k\le1716$ the ratio of the derivative at one for $U_{e-2}$ to that for $U_{1716}$ is at most $((e-1)/1717)^{2k+1}$. The script verifies
$$
-a_{1718}-\sum_{e<1718}\max(0,a_e)\left(\frac{e-1}{1717}\right)^7>9\cdot10^{-6}.
$$
Thus $P'''<0$ on $[1,\infty)$. We already have $P(1)<0.999<N(1)/(c g(1))$ and the same two interpolation conditions at $x_0$. The Hermite remainder argument in [Section 3 of the first construction](Covariance.md) now applies unchanged, including the sign comparison at negative $t$. This proves $Q>0$ on $[-s,s]$.

The real polynomial factorization and independent vertex and arc construction in Section 4 of that report yield field radius $1716/2=858$. The rule has radius $R=858+241=1099$. The [transfer lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L23-L30), martingale variance bound and rebalancing from Section 5 there give per-vertex cost at most
$$
0.120181+\sqrt{(3\cdot2^R-2)/(4N)}+2/N<0.1202
\qquad(N\ge 2^{1130}).
$$

## Reproduction and limits

Keep [covariance.py](covariance.py) beside [narrow.py](narrow.py). Run **python3 -B covariance.py** and **python3 -B narrow.py** with assertions enabled. Compare [covariance.log](covariance.log) and [narrow.log](narrow.log). The scripts use standard-library integer and rational arithmetic. The interpolation, Fourier argument, factorization and probability transfer are written proofs. The checks use the two upstream ideal-law bounds as inputs and do not replay those Lean proofs. This extension leaves the original rule, proof and theorem unchanged.
