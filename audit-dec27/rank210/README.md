# Note 210 · How small can a nonzero rank defect be?

**Theorem 1.3 and Corollary 7.5 have the stated hypotheses.** A single linear map meets both bounds when the stronger hypothesis holds. Average defect tending to zero alone permits the best possible worst-case error to grow without bound, even with the value at zero fixed. We also get an exact finite threshold for when the map itself must already be linear.

Let $G=\mathbb F_p^n$, $N=|G|$, and let $\varphi$ take values in rectangular matrices over $\mathbb F_p$. Write

$$\Delta(a,b)=\varphi(a)+\varphi(b)-\varphi(a+b),\quad D(a)=\mathbb E_b\,\mathrm{rank}\,\Delta(a,b),\quad \rho=\mathbb E_a D(a).$$

For a linear $L$ let $e(a)=\mathrm{rank}(\varphi(a)-L(a))$ and $\mu=\mathbb E_a e(a)$. These are ordinary ranks, with no division by the matrix dimensions.

## Which map is promised?

* [Theorem 1.3][main] gives $\mu\le10^7\rho$. There is no smallness assumption and no requirement that $\varphi(0)=0$. [Corollary 7.5][cor] assumes $\mathrm{rank}\,\Delta(a,b)\le r$ for **every** pair and gives $e(a)\le(2\cdot10^7+1)r$ for **every** $a$. The [formal statements][statements] and [exports][exports] agree. The constant does not depend on $p$. An integer $r$ suffices because ranks are integers.
* The paper [iterates a correction][iteration]. Lean [changes variables][change] in the discrepancy average, passes to an odd map, and [minimizes a finite objective][minimize]. A [correction step][correction] would strictly improve the objective if defect were positive, since $4{,}500{,}000/4>10^6$. The two initial bounds each cost a factor of two, giving a final cost at most $(2+2\cdot4{,}500{,}000)\rho$. Additivity implies linearity over the prime field.
* The [later application][use] takes a linear map on a subspace, extends it, and uses its **mean** error. An affine offset enters later in [Theorem 2.1][affine]. That theorem counts quadruples, so adding a constant cancels out. In the present test, adding a constant $M$ adds $M$ to $\Delta$.

In fact, for **any** linear $L$ one has $|e(a)-D(a)|\le2\mu$ pointwise. Write the error matrix as $\Delta(a,b)+(\varphi-L)(a+b)-(\varphi-L)(b)$ and use the rank triangle inequality in both directions, then average in $b$. The [Lean proof][worst] uses one direction. Thus the same $L$ works in both numbered conclusions, even under the weaker row hypothesis $D(a)\le r$ for all $a$. Any mean minimizer works too.

## Directions with zero error in the test

If $\varphi(0)\ne0$, every row contains a nonzero discrepancy at $b=0$, so the zero set of $D$ is **empty**. In all cases define $K$ to consist of the directions $h$ for which $\varphi(x+h)-\varphi(x)$ is independent of $x$. The increment is $A(h)=\varphi(h)-\varphi(0)$. Composing translations shows $K$ is a subspace and $A$ is linear there.

Choose a complement $C$ of $K$. Both $\Delta(c+h,d+k)=\Delta(c,d)$ and $\varphi(c+h)=\varphi(c)+A(h)$ hold. Apply the theorem on $C$ and extend the fit by $A$ on $K$. Neither the discrepancy distribution nor the resulting error distribution changes upon lifting. The error on $K$ is exactly $\mathrm{rank}\,\varphi(0)$.

When $\varphi(0)=0$, $H=\{a:D(a)=0\}=K$ and **every mean minimizer agrees exactly on $H$**. Given $L$, choose uniformly a linear $T:C\to H$ and put

$$L_T(c+h)=L(c+T(c))+A(h-T(c)).$$

The error on the whole coset is the old error at $c+T(c)$. This never raises the maximum. For $c\ne0$, extend $c$ to a basis to see that $T(c)$ is uniform on $H$. Hence the expected mean on each such coset is unchanged. On $H$ the new error is zero, a strict improvement if $L$ disagreed anywhere there. Without normalization, the constant scalar map 1 on $\mathbb F_2$ has $K=G$ and $A=0$, yet the identity has mean error $1/2$ against the zero map's 1.

## The exact boundary at zero

Assume both matrix dimensions are positive. The minimum **positive** value of $N^2\rho$, the total rank over ordered pairs, is

| Domain | Minimum positive total |
|---|---:|
| $N=1$ | 1 |
| $N=2$ | 4 |
| $N\ge3$, characteristic two | $3N-6$ |
| $N\ge3$, odd characteristic | $3N-5$ |

For $N\ge12$, equality requires a linear map changed by rank one at exactly one **nonzero** input. If either matrix dimension is zero, there is no positive defect.

Here is the counting argument. Write $Q$ for the number of nonzero discrepancies, so $Q\le N^2\rho$. First suppose $9Q<2N^2$. For each $a$, take the most frequent value $L(a)$ of $g_a(y)=\varphi(a+y)-\varphi(y)$. Two independent samples $y,z$ give equal values unless at least one of the tests on $(a+y,z-y)$ and $(y,z-y)$ fails. Both pairs are uniform. Thus the collision probability exceeds $5/9$. The largest atom $t$ is at least this probability, and the latter is at most $t^2+(1-t)^2$. Hence $t>2/3$.

The identity $g_{a+b}(y)=g_a(b+y)+g_b(y)$ now gives additivity, since all three modal events intersect. If $k$ inputs disagree with $L$, then $2kN\le3Q$. Also

$$3k(N-2k)\le Q,\qquad 3\mu(1-2k/N)\le\rho\le3\mu.$$

Indeed $a,b,a+b$ are pairwise independent. Conditional on any one input, both other errors vanish with probability at least $1-2k/N$. On the three disjoint events with exactly one nonzero error, the discrepancy has that error's rank. This proves both lower bounds. The upper bound is subadditivity.

The two count inequalities imply $k<N/10$ under $9Q<2N^2$ ([integer check](Robust.lean)). For $N\ge12$, a total no greater than $3N-5$ ensures this regime. With $k\ge2$ the first lower bound already exceeds $3N-5$. A positive total leaves exactly one changed input.

For a change by rank $R$ at a nonzero point, exactly $3(N-2)$ pairs have one hit. Of the pairs with two hits, only taking the exceptional point twice can contribute, giving twice the error matrix. The total is therefore $R(3N-6)$ in characteristic two and $R(3N-5)$ otherwise. A change at zero gives $R(3N-2)$. This proves the large case and gives the upper examples for every $N\ge3$.

For $N=11$, a hypothetical smaller total gives $Q\le27$. Each collision count is at least $121-54=67$. A largest multiplicity at most 7 would give at most $7^2+4^2=65$ collisions. Thus the same correction works, and the count inequalities force $k=1$, a contradiction. [Boundary.lean](Boundary.lean) checks the arithmetic. For the other orders below 12, [the finite check](check.py) projects onto any entry with a failed equation. The scalar failure count is bounded by the original total rank. Conversely scalar examples embed in one matrix entry. Subtracting the unique linear map matching the basis values preserves every discrepancy, so enumerating all remaining table entries suffices. Order one is immediate.

## What exceptional points can hide

In the regime $9Q<2N^2$, the recovered $L$ is the unique mean minimizer even among affine fits. For a nonzero affine perturbation $B$ of $L$, let $v$ be the mean rank of $B$. Its maximum rank is at most $3v$ by averaging $B(a)=B(a+x)+B(a+y)-B(a+x+y)$ over independent uniform $x,y$. The mean cost rises by at least $v-2(k/N)3v>0$. Indeed, on the correct inputs one pays the full rank of $B$, and on the others one saves at most that much.

In this regime, each row's most frequent discrepancy matrix equals $(\varphi-L)(a)$, since the two other errors vanish with probability greater than $4/5$. If $\rho<2/9$, the rank bound also gives $\mu<1/4$, so rounding $D(a)$ to the nearest integer recovers $e(a)$ exactly. Still, changing the zero map on $\mathbb F_2^n$ by $I_n$ at one nonzero point has $\rho=n(3N-6)/N^2\to0$. Every linear fit has maximum error at least $n/3$ by the triangle inequality on a pair with discrepancy rank $n$.

Meeting both bounds need not mean minimizing both errors. On $\mathbb F_2^4$ change zero to $I_2$ at one nonzero point. The [enumeration](expected-python.log) finds zero is the unique mean minimizer even among affine maps. Its maximum error is two. A linear functional taking value one at the point times $\mathrm{diag}(1,0)$ has maximum error one.

## A robustness check with a positive rank allowance

Suppose only a fraction $\eta<2/9$ of pairs have rank above $r$, with **no bound on their ranks**. There is a linear fit with error at most $240{,}000{,}017r$ outside at most $3\eta/2$ of the inputs. This is a consequence with an exceptional set. It does not upgrade the theorem's average conclusion to an unrestricted pointwise one.

For each $a$, two samples of $g_a$ are within rank $2r$ with probability above $5/9$ by the same two-test argument. Choose a sample center $\psi(a)$ maximizing the mass $t$ of its closed $2r$-ball. Its $4r$-ball has mass above $2/3$. Otherwise $5/9<t\le2/3$ and at least one third of the samples have a $2r$-ball disjoint from the center's $2r$-ball. The mean ball mass would be at most $(2t+1-t)/3\le5/9$.

Intersecting the three events within $4r$ of their centers shows that $\psi$ has discrepancy rank at most $12r$ everywhere. Apply Corollary 7.5 to $\psi$. Wherever $\varphi(a)$ differs from $\psi(a)$ by rank above $5r$, more than two thirds of row $a$ must exceed $r$. Counting these rows and adding $5r$ to the fit bound proves the claim. No optimality of the cutoff or constant is asserted.

## Verification boundary

Run `sh replay.sh > verified.log && cmp verified.log expected.log` here with Lean 4.34.1 via Elan and Python 3. The [runner](replay.sh) checks [22 axiom reports](expected.log) and the [finite log](expected-python.log).

[Rows.lean](Rows.lean) checks summation, the common bound and rounding. [Directions.lean](Directions.lean) checks translation, quotient and representative identities with the algebraic laws explicit. [Robust.lean](Robust.lean) and [Boundary.lean](Boundary.lean) check the count and rank inequalities under their stated premises. The independent Python checks include all small scalar orders needed for the table, all scalar maps on $\mathbb F_2^3$, all affine fits in the two-by-two example and all six-point symmetric reflexive relations for the ball argument. The matrix, probability and random-complement arguments above are written proofs. The Std files do not import or rebuild upstream Mathlib.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/intro.tex#L48-L58
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/test.tex#L179-L187
[iteration]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/test.tex#L163-L177
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Statements.lean#L35-L47
[exports]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Main.lean#L17-L19
[change]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest.lean#L20-L54
[minimize]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest.lean#L56-L79
[correction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest/Correction.lean#L181-L192
[worst]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest.lean#L81-L94
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/FreimanRuzsa.lean#L116-L138
[affine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Statements.lean#L49-L58
