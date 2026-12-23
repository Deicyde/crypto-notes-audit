# Note 151 · How far can the square-by-square proof go?

The [main theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/intro.tex#L11-L19) gives a lower bound of $n^{5/2}/1500$ on the number of leaves in a monotone formula for majority. The [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Statements/MonotoneFormulas.lean#L11-L13) agrees with it. I found a stronger bound and a limit on the technique.

For every $n\ge1$ the same minimum is at least

$$
\max\left\{\frac{n^{2.5}}{343},\ \frac{n^{2.53}}{2140},\ \frac{n^{2.53579}}{5\,800\,000}\right\}.
$$

The [original estimates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/monotone.tex#L26-L34) stop at an exponent near 2.51037. With the paper's allocation of the other three corners to each square, the exact limiting exponent for uniform weights lies **between 2.53579272 and 2.53579273**. A pair of 105-bit functions fails this local comparison at 2.5358. On the entire cube it still satisfies the desired inequality. Neither the theorem nor the global method has been refuted.

## What is being tested

The sensitivity $s_f(x)$ counts the bits that change $f$ when flipped alone. For two monotone functions $f,g$, set $h=f\wedge g$. At a point $x$ the slack is

$$
D(x)=s_f(x)^q+s_g(x)^q-s_h(x)^q,\qquad q=2+d,\quad 1/2\le d\le1.
$$

We want $\sum_x w(x)D(x)\ge0$ whenever the weights are positive and adjacent weights have ratio at least $\theta$ in either direction, $0<\theta\le1$. Complementing all bits and both functions gives the OR case.

A deficit is possible only at a top where $f=g=1$. Write $a,b$ for the numbers of bits sensitive only for $f$, only for $g$, and $m$ for the number sensitive for both. Put $A=a+m$, $B=b+m$, $M=(A+B)/2$. If $ab=0$, the slack is nonnegative. Otherwise each of the $ab$ pairs of private bits determines a square with this top. Flipping either of the pair breaks one function, flipping both breaks both. These are the [mixed faces](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/monotone.tex#L40-L61).

The local test keeps the paper's allocation $\tau$ to these squares. At each top it asks whether the allocated amounts sum to at least its weighted deficit. The proof below also works by checking every face against an equal share of that deficit. The extremal examples have identical allocations at all faces of the chosen top, so the two tests have the same universal cutoff.

## 1. The exact top cost

Define

$$
C(d)=\max_{0<t\le1}\frac{(1+t)^q-2}{t^2}.
$$

Then $-D(x)\le ab M^d C(d)$. To prove it, add $m^q$ to the deficit as in the [original integral](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/monotone.tex#L45-L49). After division by $ab$ the result is

$$
q(q-1)\,\mathbb E[(m+aU+bV)^d]
$$

for independent uniform $U,V$ on $[0,1]$. At fixed $a+b$ and $m$, this is maximized at $a=b$. Indeed, average the expression with the one obtained by exchanging $U,V$ and apply concavity to that pair. Subtracting $m^q/(ab)$ also favors equality since $ab$ is maximal there. With $a=b=tM$ and $m=(1-t)M$, the exact normalized deficit is the function maximized in $C(d)$.

The derivative has the sign of $4-H(t)$, where $H(t)=(1+t)^{1+d}(2-dt)$. Since $H'(t)=(2+d)(1+t)^d(1-dt)$, it increases strictly up to the endpoint. Also $H(0)=2$ and $H(1)\ge4$. The latter follows from concavity of $\log H(1)$ in $d$ and its endpoint values on $[1/2,1]$. The maximizing $t$ is the unique root $H(t)=4$, and

$$
C(d)=\frac{2q}{t(2-dt)}.
$$

## 2. How much a face receives

At the bottom $z$ of the square let $u,v$ count the bits private to $f,g$ respectively. At the two side corners the sensitivity of the function still equal to one is at least $A$ or $B$, by monotonicity. Keep a factor $\theta$ at these **neighbors** of the top and use $\theta^2$ only at the opposite corner. For $r=\sqrt{(u^2+v^2)/2}$ the [face allocation and Hölder inequality](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/monotone.tex#L58-L69) give

$$
\begin{aligned}
\frac{\tau}{w(x)}
&\ge \theta\left(\frac{A^{1+d}}v+\frac{B^{1+d}}u\right)
       +\theta^2\frac{u^q+v^q}{uv}\\
&\ge 2\theta M^{1+d}/r+2\theta^2 r^d\\
&\ge M^d K(d,\theta),\\
K(d,\theta)&=2(1+d)d^{-d/(1+d)}\theta^{(2+d)/(1+d)}.
\end{aligned}
$$

The middle line uses $1/d\le2$, $uv\le r^2$ and the power mean inequality. The last line minimizes at $r/M=(d\theta)^{-1/(1+d)}$. The allocation spends at most the available slack off the tops. At a bottom there are $uv$ faces. At a side its credit is split equally over its downward sensitive edges, then equally over the faces using each edge. Edges with no such faces spend nothing. Thus **$C(d)\le K(d,\theta)$ suffices**.

## 3. Sharpness and the global check

Suppose $C(d)>K(d,\theta)$. For large integers $M$ take $a=b$ nearest to $tM$, $m=M-a$, and $u=v$ nearest to $M(d\theta)^{-1/(1+d)}$. Use two disjoint blocks of $a+u-1$ bits and a further $m$ bits shared by both functions. Each function requires at least $a$ ones in its own block and every shared bit to be one. Fix a top $x$ with both counts exactly $a$ and all common bits on. Set $w(y)=\theta^{\operatorname{dist}(x,y)}$ using Hamming distance.

On every mixed face at $x$, the side sensitivities used in the allocation are exactly $M$, the bottom has exactly $u$ private bits of each kind and no common ones, and the weights attain both lower bounds. As $M$ increases, the normalized deficit per face and allocation converge to $C$ and $K$. Hence a strict violation has a finite witness.

For uniform weights the ratio $C/K$ increases strictly with $d$. The maximizing $t$ exceeds $1/2$ because $H(1/2)\le(3/2)^2(7/4)<4$. Holding that $t$ fixed as $d$ increases, the logarithmic derivative of the positive objective in $C$ exceeds $\log(1+t)>\log(3/2)$. The logarithmic derivative of $K(d,1)$ is $-\log d/(1+d)^2\le(4/9)\log2<\log(3/2)$, using natural logs. Reoptimizing can only increase the ratio. Continuity and the certified opposite signs at the two quoted endpoints give the unique cutoff.

**A concrete witness.** At $q=2.5358$ take $a=19$, $u=33$, $m=3$. There are two blocks of 51 bits and three shared bits. With uniform weights the shortfall at a tight top after all 361 faces pay is

$$
41^q-2\cdot22^q-361\left(\frac{2\cdot22^{q-1}}{33}+2\cdot33^{q-2}\right)
\ \in (0.03991570,0.03991572).
$$

Only such tops can have a deficit. Turn off any one of the three common bits there. The resulting point has one common sensitive bit, no private ones and slack one. It pays into no mixed face, and the three points allocated this way to every tight top are all distinct. So there is more than enough unused slack for this pair. A second calculation, weighting all 10,816 block-count profiles by their binomial multiplicities, places the global **mean** slack strictly between 2.84918037 and 2.84918038.

## 4. Consequences for the theorems

By induction over the gates, the weighted mean of $s_f^q$ is at most the leaf count. For odd $n$, use the [weights in the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/monotone.tex#L72-L85) $\theta^j$ at distance $j$ from the two central layers. Each pair of layers has cardinality at most that of the central pair. Thus the central pair gets probability at least $1-\theta$, and there the sensitivity of majority is $(n+1)/2$. For even $n$ fix one input to one to obtain majority on $n-1$ bits. In either case the bound is at least $(1-\theta)(n/2)^q$.

| $q$ | $\theta$ | Certified denominator in $n^q/D$ |
|---|---|---|
| 2.5 | 0.9835 | 343 |
| 2.53 | 0.9973 | 2,140 |
| 2.53579 | 0.999999 | 5,800,000 |

There is also a [shrinkage consequence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/shrinkage.tex#L65-L77). For $Q=2.53579$ and $L$ the minimum monotone formula size, the expected size after the paper's random restriction is $O(p^Q L+pL^{1/Q})$. Use the slightly larger certified **unweighted** moment $q'=2.535791$ in the probability of a critical piece. The bound $\min(1,ps)^3\le(ps)^{q'}$ still holds. Set the cutoff to $p^{-Q}$ and $k=1+Q\log_2(1/p)$. The count of large or nonsimple pieces is at most $2p^Q L+2^{61} k^2 p^{q'}L$ in expectation. Since $k^2p^{q'-Q}$ is bounded on $(0,1]$, this is $O(p^Q L)$. The remaining term follows from influence at most $L^{1/Q}$ and the [restriction identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/shrinkage.tex#L50-L52). The implicit constant can be very large.

These are written extensions of the monotone proof. They do not change the separate bounds for general formulas or circuits. No claim of priority is made. The numerical certificates and the finite example are in [bounds.py](bounds.py) and its [log](bounds.log). The code bounds natural logarithms by rational series with rigorous tails. It uses no floating-point comparisons. The general inequalities above have not been formalized in Lean.
