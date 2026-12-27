# Note 196 · What the observations determine after doubling

**Two walks can agree on their observed behavior at every time yet reach uniformity at different times.** Both meet the hypotheses of [Theorem 1.3][thm] with equality in its mixing test. The first becomes exactly uniform after two independent steps. The second needs three. They agree in three ways.

* For every tuple length through $t$, their entire one-step transition matrices agree.
* At **every** tuple length, they have exactly the same one-step collision score.
* At **every** positive number of steps, they agree on the probability of fixing each particular tuple. At each of those times every expected shuffle count, for every length and every shuffle, equals its uniform value.

The discrepancy in the collision score after two steps comes entirely from the first two levels beyond $t$, where the denominator in [finding 63](../../statement-comparisons/Levels.md) vanishes. We give the **exact interval** of possible product scores with all these input data held fixed. Dropping the first bullet admits a much larger discrepancy, even at the same raw observations in [finding 64](../../model-examples/Walk.md).

**The main theorems survive.** The intervals below fit within the printed bound. The proof uses extra information about how independent draws compare. It also bounds the higher levels separately.

## Size of the ambiguity

Take any allowed $n,t$ with $3t\le n$. Set $r=t'$ as in the theorem, $m=t+2$ and

$$
d=\frac1{64\binom nm},\qquad B_k=\binom{k}{t+1}+\binom{k}{t+2}\quad(0\le k<n).
$$

In this range $t+2\le r\le 41t/40<n/2$. Indeed $t\log t/\log n\ge10^6\log n$ at the threshold. For an explicit instance take $n=2^{28}$ and $t=2^{26}$ as in the [previous check](../../findings-62-65/Walk.md). For the data constructed below, the following are sharp over **all pairs of input laws** sharing those data. The two factors are drawn independently.

| Input information fixed for both laws | Minimum $a_r$ of the product | Maximum $a_r$ of the product |
|---|---:|---:|
| All three bullets | $1$ | $1+625d^4 B_r$ |
| Scores, return probabilities and shuffle counts only | $1$ | $1+r/t^2+625d^4 B_r$ |

Every value between the endpoints in the first row occurs. Using **the same law twice**, we exhibit $1$ and $1+144d^4 B_r$ in that row. In the second row even the main term $r/t^2$ is invisible to the observations. The first row's ambiguity is tiny. For this family we can see that directly. The threshold implies $t\ge10^6\log n$ and $n\ge 2m$. Hence $\binom nm\ge(n/m)^m\ge2^m$ and $B_r=\binom{r+1}m\le2^{r+1}$. Thus

$$
625d^4B_r < 2^{r+1-4m}<2^{-2t}<n^{-1000000}.
$$

This bound concerns the particular input profile here. The [earlier high-level estimate](../../findings-62-65/Levels.md) applies to arbitrary admissible input laws.

## Constructing the laws

Write $U$ for uniform on the symmetric group, $A^*$ for the law of the inverse and $AB$ for convolution in the order $gh$ with independent draws $g,h$. Extend these operations linearly to signed measures. Write $T_k$ for the expected number of fixed ordered distinct $k$-tuples. A [shuffle count][shuffle] permits a specified rearrangement of their positions. The [collision score][score] is $a_k(A)=T_k(A^*A)$.

### A term visible to one point

Fix a label $i$. Write $R_a$ for uniform on the permutations sending $i$ to $a$, and $H=R_i$. Choose a distribution $p$ on labels and put

$$
F=\sum_a p_aR_a-U,\quad
\lambda=\frac{np_i-1}{n-1},\quad c=\frac{n\sum_a p_a^2-1}{n-1}.
$$

Then $F^2=\lambda F$, $F^*F=c(H-U)$ and $H^2=H$. In fact $R_aR_b$ sends $i$ to $a$ when $b=i$, and otherwise uniformly to a label other than $a$. The product $R_a^*R_b$ fixes $i$ when $a=b$, and otherwise sends it uniformly away from itself. In each case the remaining images are uniform conditional on the image of $i$, by invariance under right multiplication by the stabilizer of $i$.

Take $p_i=1/n$ and place all remaining mass on one other label. Thus $\lambda=0$, $c=(n-2)/n$ and $F^2=0$. Put $\alpha=1/\sqrt{ct}$. For $k<n$ the stabilizer has $k+1$ tuple orbits, given by the position of $i$ or its absence. Averaging over the stabilizer gives $T_k(H-U)=k$. At $k=n$ this is $n-1$.

### Two levels invisible to $t$ points

This extends the [signed block argument](../../findings-62-65/Levels.md) by moving **between** three blocks. On $t+4$ labels choose three disjoint pairs. Delete pair $a$ from those labels to form $D_a$, for $a=0,1,2$. Each block has size $m$, and any two differ by two labels in each direction. There are enough labels since $3t\ge t+4$. Let $K$ be the setwise stabilizer of $D_0$. Put $\eta(g)=\operatorname{sgn}(g|_{D_0})/|K|$ on $K$ and zero elsewhere. Choose $h_a$ sending $D_0$ to $D_a$, with $h_0=1$. Using point masses for individual permutations, set

$$
E_{ab}=h_a\eta h_b^{-1}.
$$

These signed measures have total mass zero, $E_{ab}^*=E_{ba}$, and

$$
E_{ab}E_{ce}=\mathbf1_{b=c} E_{ae}.
$$

For matching indices use $\eta^2=\eta$ by multiplicativity of the sign. Otherwise insert a transposition of the two labels of $D_b\setminus D_c$ between the factors. It negates the first factor and fixes the second. The same cancellation shows that all products between an $E_{ab}$ and $F$ or $F^*$ are zero, in either order. Choose a transposition inside the relevant block avoiding the one label that the adjacent coset fixes as input or output.

Each $E_{ab}$ has zero transition matrix through length $t$. Two unused source labels in $D_b$ can always be transposed. For $a\ne b$ the signed probability of fixing **any specified tuple** is zero even at longer lengths. Every permutation in the support sends $D_b$ to $D_a$, so the tuple cannot contain a point of $D_b\setminus D_a$ if it is fixed. Otherwise both such points are available for cancellation.

Finally $T_k(E_{aa})=B_k$ for $k<n$. The stabilizer orbits are indexed by the positions occupied by block labels. Each orbit contributes the average sign over the stabilizer of one tuple, which is zero unless at most one block label is unseen, and one otherwise. This counts exactly the position patterns with $m-1$ or $m$ block labels. At $k=n$ only the second choice fits, so put $B_n=\binom nm$.

### Same observations, different powers

Take

$$
P=U+\alpha F+5dE_{10},\qquad
Q=U+\alpha F+d(3E_{10}+4E_{21}).
$$

These are strictly positive probability laws. Each $dE_{ab}$ costs at most $1/(64n!)$ at a permutation since $|K|=n!/\binom nm$. The first two terms supply at least $(1-\alpha)/n!$ and $\alpha\le\sqrt{3}/2<1-8/64$. This also covers the mixtures below.

Multiplying gives

$$
P^2=U,\qquad Q^2=U+12d^2E_{20},\qquad Q^3=U.
$$

In particular the second law's square differs from uniform by exactly $6d^2$ in total variation, since the sum of the absolute weights of $E_{20}$ is one. At one step the two probabilities of fixing a specified tuple agree because the off-diagonal terms contribute zero. The same holds at two steps, and later both laws are uniform.

For either law $A$, the matrix of $A-U$ on any tuple space has cube zero. It commutes with every coordinate shuffle, so its product with a shuffle also has cube zero and trace zero. The same reasoning applies to all positive powers of $A-U$. Since $A^s=U+(A-U)^s$ for $s\ge1$, every expected shuffle count is the uniform value one.

On taking the inverse comparison instead,

$$
P^*P=U+(H-U)/t+25d^2E_{00},\qquad
Q^*Q=U+(H-U)/t+d^2(9E_{00}+16E_{11}).
$$

Hence both input scores at length $k$ are $1+\min(k,n-1)/t+25d^2B_k$. In particular they are exactly two at $t$ and larger at $t+1$. At the output $a_k(P^2)=1$ and $a_k(Q^2)=1+144d^4B_k$.

## Why the two ranges are sharp

For any input $A$ with this score profile, let $b_j(A)$ denote the [level trace][levels] of **its comparison law** $A^*A$. In the [tuple decomposition][young] this is the squared Frobenius norm of the matrix for $A$ on the representation at level $j$. For $k\le r$,

$$
a_k(A)=1+\sum_{j=1}^k\binom kj b_j(A).
$$

The system has diagonal one. The input profile forces $b_1=1/t$, $b_{t+1}=b_{t+2}=25d^2$ and all other positive levels through $r$ to vanish. For any two laws $A,C$, matrix multiplication on each level gives $b_j(AC)\le b_j(A)b_j(C)$ by submultiplicativity of the Frobenius norm. This proves the second upper bound. It is attained by $P^*P$ since $H-U$ and $E_{00}$ are mutually annihilating self-adjoint idempotents. Inversion preserves all the scores and every fixed-tuple probability of every power, and $P^*$ also squares to $U$. The lower bound one follows from the row sums and is attained by $P^2$.

If both one-point matrices agree with that of $P$, the product on one point is uniform. Thus $b_1(AC)=0$, proving the first upper bound. To hit the entire interval while keeping even the $t$-point matrices, use $A_xP$ for $0\le x\le1$, where

$$
A_x=U+\alpha F+5d\left(xE_{01}+\sqrt{1-x^2}\,E_{02}\right).
$$

The sum of the two coefficients in units of $d$ is at most $5\sqrt2<8$. The new law squares to $U$, has the same return and shuffle observations as $P$, and agrees through length $t$. Its input scores agree because the off-diagonal terms in $A_x^*A_x$ have trace zero and the two squared weights sum to $25d^2$. Now $A_xP=U+25d^2xE_{00}$, so the product score is $1+625d^4x^2B_r$.

## A strict failure of the shortcut

The examples above have equality in the raw shuffle inequality even though they conceal the product score. To test a **strict** failure within the mixing premise, change $p$ to a point mass away from $i$ in $P$ and reset $\alpha=1/\sqrt t$. Now $c=1$ and $\lambda=-1/(n-1)$. The input scores are unchanged. Let $\ell$ be the [long length in the proof][long] and shuffle its first $\lfloor\ell/2\rfloor$ entries. If the shuffle fixes $f$ positions overall, then

$$
T_\ell(P,\pi)=1+\alpha\lambda f,\qquad
T_\ell(P^2)=1+\alpha^2\lambda^2\ell.
$$

Indeed $FH=F$ and $HF=\lambda(H-U)$, so cyclicity of trace and commutation with the shuffle replace $F$ by $\lambda(H-U)$. The shuffle fixes exactly the absent orbit of $H$ and the $f$ fixed positions. The off-diagonal block term again has zero twisted trace. Thus every raw shuffled trace lies strictly between zero and one, while the trace of the square is strictly above one.

This last test uses a directed law as Theorem 1.3 permits. The [earlier inverse-symmetric example](../../findings-62-65/Walk.md) separately covers the symmetry suggested by the [overview][overview]. The [paper][cor] requires positive definiteness and [switches matrices explicitly][comparison]. [Lean][switch] passes to a comparison law before it applies that bound. The [comment on levels][levels] has a different issue. The checked product inequality is valid with a zero coefficient, and [the proof][split] uses the quotient only in the low range. Our examples explain why both distinctions matter. They test the actual doubling theorem and make no assertion that the [initial generator selection][initial] in the diameter proof produces these laws.

## Reproduction and limits

Run the [exact enumeration](walk_products.py) and compare with [the output](walk_products.log).

~~~sh
python3 -B walk_products.py | diff -u walk_products.log -
~~~

On six labels with $t=2$ the program multiplies the full laws using integer pairs for quadratic radicals. It checks the input matrices, all collision scores of both inputs and the selected products, all fixed sets and cycle types for the two walks through step two, four points in the fixed-transition interval and both shuffles in the strict test. Equality by cycle type implies equality of shuffle counts because relabeling gives a bijection of counted tuples. The small model checks algebra outside the numerical threshold. The level decomposition and the full-size statements are written arguments. No upstream Lean project was rebuilt.

[thm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L39-L50
[shuffle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/trace.tex#L12-L20
[score]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L30-L35
[levels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Levels.lean#L42-L61
[young]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/levels.tex#L4-L18
[long]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/levels.tex#L27-L36
[overview]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/README.md#L11-L33
[comparison]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/idea.tex#L7-L13
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/trace.tex#L22-L33
[switch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L113-L118
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L55-L70
[initial]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L62-L74
