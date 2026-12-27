# Note 209 · How much of the OR lower bound follows without the disputed rounds?

**The lower bound survives findings 59 and 60.** A direct calculation avoids both disputed round definitions whenever $\log_2(2n/\ell)\le19800/7$. It uses a sharp four-bit test at the high-error end of the theorem. At the low-error end, a subtle output convention makes a difference.

For $n\ge2$ over a characteristic-zero field, the least degree at that endpoint is **$n-1$**. Requiring every polynomial to output only bits, even when it is wrong, raises the least degree to **$n$**. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L9-L13) and [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Definitions.lean#L23-L38) agree on allowing arbitrary field values on errors. Both require the probability bound at every input and the degree bound on every member of the support.

## A bound from counting errors

Let $N=2^n$, $\ell=\log_2(1/\varepsilon)$ and $L=\log_2(2n/\ell)$. Let $P$ be any proposed random polynomial of degree at most $d$ in the [stated range](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L27-L32), so $1/N\le\varepsilon\le1/3$. The range is empty when $n<2$.

With probability at least $1-\varepsilon$, $P(0)=0$. On such a draw $1-P$ is nonzero at zero. By the [support bound on the cube](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Facts.lean#L129-L139), it is nonzero on at least $N2^{-d}$ points. All except zero are errors. Counting expected errors on the nonzero inputs gives, for $d\le n$,

$$
(1-\varepsilon)(N2^{-d}-1)\le(N-1)\varepsilon.
$$

Keeping the subtraction of one before averaging matters. Rearrangement gives $2^{-d}\le 2\varepsilon$ because $(N\varepsilon-1)(1-2\varepsilon)\ge0$. This also holds trivially for $d>n$. Thus $d\ge\ell-1$. Since $\ell>1$ and $d$ is integral, $d\ge1$ and $\ell\le d+1\le2d$.

### A sharp test at the upper end of the error range

On four bits the least possible worst-case error for a random affine polynomial is **$13/38$**, strictly above $1/3$. Score a correct answer on a singleton or on the all-ones input with 3 points. Give each other nonzero input 1 point. The total is 25.

A homogeneous linear form scores at most 12 points. To see this, let $r$ count coefficients equal to one and let $t$ indicate that the sum of all four coefficients is one. There are $r+t$ hits of weight 3.

* If $r+t\le2$, there are at most eight hits by pairing inputs along any nonzero coefficient. The zero form has none. Giving the heavy hits two extra points each leaves a total of at most 12.
* If $r=4$, only the four singletons hit. If $r=3$, the last coefficient is some $b\ne1$. If $b=0$, three pairs also hit. If $b=-1$, three triples also hit. No other value of $b$ contributes a pair or triple. When $t=1$ we have $b=-2$ and neither is possible.
* If $r=2$ and $t=1$, the other two coefficients sum to $-1$. A successful pair needs a zero and a one. A successful triple needs both ones and a $-1$. This gives at most two pairs and one triple alongside three heavy hits.

Any affine draw correct at zero is homogeneous. Its weighted mistakes off zero total at least 13. If the worst error is $e$, averaging gives $25e\ge13(1-e)$, so $e\ge13/38$.

To meet this bound, give the constant one probability $13/38$. With the remaining probability take a nonempty subset $S$ of the four coordinates with the same weights as the inputs, normalized by 25, and output $\sum_{i\in S}x_i$. At a nonzero input with $s$ ones, exactly one selected one is needed. The weight of such subsets is $s2^{4-s}+2(s+\mathbf 1_{s=1})=12$. Every input therefore has error $13/38$.

Two independent draws $A,B$ from just the homogeneous part give a quadratic $1-(1-A)(1-B)$ with error zero at zero and $(13/25)^2<1/3$ elsewhere. Thus the degree at error $1/3$ on four bits is exactly two. For any $n\ge4$, restriction to four variables gives the same lower bound of two.

### How far the elementary argument goes

For $L\le1650$, $\ell\le2d$ suffices. If $L>1650$, then $n\ge4$ and $n-\ell\ge7$ since $n=2^{L-1}\ell$. Consequently $d\ge2$. For $\varepsilon\ge1/5$, $\ell\le\log_2 5<7/3\le7d/6$. For $\varepsilon\le1/5$ the unrounded support estimate above gives

$$
2^{-d}\le\frac{\varepsilon}{1-\varepsilon}+\frac1N
\le\left(\frac54+\frac1{128}\right)\varepsilon
<2^{1/3}\varepsilon.
$$

Thus $\ell<d+1/3\le7d/6$ in this case as well. This proves the main inequality $d\ge\ell L/3300$ through $L=19800/7$ without random lifetimes, growth factors or any definition of a good round. The [upstream proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L110-L131) switches to many scales at $L>27$. Its [one-scale estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L67-L76) rounds the factor to 2.5.

For $L>19800/7$ we use the [earlier audit](../../findings-59-61/Prefix.md) for a separate many-scale argument over the reals. It tests the first half of the scales and reserves later observations for scoring. This avoids the altered admissibility and lifetime choices in [59](../../statement-comparisons/Admissibility.md) and [60](../../statement-comparisons/Lifetimes.md). That argument needs the growth and averaging lemmas.

The real-field comparison suffices for every field of characteristic zero. For each draw, record the inputs where it is correct. Matching OR there with degree at most $d$ is a consistent linear system in the monomial coefficients, with entries and right-hand sides in $\{0,1\}$. Row reduction over the rationals remains valid in any field of characteristic zero. Thus a rational solution exists, and replacing the draw by that polynomial can only improve the success probabilities. This works in both directions between any two such fields.

## The lower endpoint and the output convention

Write $\delta_z(x)=\prod_{i:z_i=1}x_i\prod_{i:z_i=0}(1-x_i)$ for the indicator of one vertex, and $w(z)$ for its number of ones. For every vertex $z$, put

$$
P_z(x)=1-\delta_0(x)+(-1)^{w(z)}\delta_z(x).
$$

The degree-$n$ terms cancel. Each $P_z$ fails only at $z$, so choosing $z$ uniformly gives error $1/N$ at every input with degree at most $n-1$. Together with $d\ge\ell-1$ this proves equality at the endpoint. It reproduces [the two-bit test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Sanity.lean#L138-L149) in every dimension.

There is little freedom at equality. Every polynomial of degree below $n$ misses at least one input, since OR has nonzero degree-$n$ coefficient after multilinearization. At error $1/N$ the expected number of errors is at most one, so every positive-probability draw misses exactly one input and each input gets that role with probability $1/N$. For a fixed missed input there is only one possible table. The difference from OR is a scalar multiple of $\delta_z$, and canceling the degree-$n$ coefficient forces the scalar above. Thus any finite optimal law needs at least $N$ distinct tables.

For nonzero even-weight $z$, $P_z(z)=2$. If one instead insists on Boolean-valued tables, every draw of degree below $n$ must make a mistake at **zero or an odd-weight vertex**. Indeed the signed sum of table values with signs $(-1)^{w(x)}$ vanishes for any degree below $n$, since each monomial omits a coordinate. OR has signed sum $-1$. Errors only at nonzero even-weight vertices would decrease that sum further, as an integer embedded in the field.

This gives the exact error threshold $1/(N/2+1)$ in the Boolean-output variant. The lower bound follows by summing the probabilities of mistakes on the indicated $N/2+1$ inputs. Uniformly choosing $P_z$ on just those inputs attains it. Throughout $[1/N,1/(N/2+1))$, the stated model has degree $n-1$ because $2^{-d}\le2\varepsilon<4/N$, whereas the variant has degree $n$.

## Probability spaces and reproduction

The [additional formulation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Statements.lean#L27-L36) permits degree violations on a null set. Its [reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Sanity.lean#L87-L113) takes a measurable superset of equal outer measure for each error event and partitions outcomes by membership in those supersets. Every positive-mass part contains a degree-compliant representative. Its mistakes can occur only at marked inputs. This gives a finite law satisfying the original bounds even without assuming that the coefficient map is measurable. The [main file](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Main.lean#L12-L26) uses that implication in the correct direction.

Run [affine.py](affine.py) with `python3 -B affine.py` and compare [affine.log](affine.log). It checks all 940 independent systems of four hits, giving 95 distinct coefficient vectors, and verifies the proposed law on all 16 inputs. This search suffices because any maximal collection of simultaneous hits spans the four-dimensional space. Otherwise one could add an independent cube point with prescribed value one.

Run `python3 -B endpoint.py` and compare [endpoint.log](endpoint.log). [The script](endpoint.py) reconstructs multilinear coefficients over the integers, tests the one-error tables through eight bits and exhausts all 65,808 Boolean tables in dimensions two through four. The arguments above are written proofs. No new Lean build was run.
