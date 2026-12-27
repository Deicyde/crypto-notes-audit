# Note 210 · The small primes and the cutoff on correlation

**Theorem 1.1 survives at both small primes.** The cap on $\delta$ matters. Over three elements there is a function of norm **one** whose best correlation with a classical cubic is only **0.84403** after rounding. It rules out the same power bound on the entire open interval $0<\delta<1$. Both [the paper][paper] and [Lean][claim] require $\delta\le1/2$. We checked this example, the precise loss at both small primes and the distinct probability used in Corollary 1.2.

## Where the proof uses the hypotheses

[Correlation][defs] is the magnitude of the mean against the conjugated phase. Although the norm definition takes an absolute value of the fourth derivative average, averaging over the last direction and base point gives the average squared magnitude of the third derivative mean. The absolute value changes nothing.

In characteristic three a symmetric trilinear form can have a nonzero diagonal, but a classical third derivative cannot. The [paper][integrate] and [formal proof][symm] replace the form by one projected onto the kernel of its diagonal, of codimension at most one. The [final step][main] gets an actual polynomial of total degree at most three. In characteristic two the [intermediate witness][binary] takes eighth-root values as a phase. The [introductory remark][quarter] about fourth roots is compatible with this, as the following direct calculation shows.

## Sharp conversion, including the obstruction at norm one

Write $e(t)=\exp(2\pi i t)$. Suppose $P$ takes values in $\mathbb R/\mathbb Z$ and all fourth differences vanish. Subtract $P(0)$ freely, since this only rotates a correlation. Use $(p,M)=(2,8)$ or $(3,9)$ on the vector space over the field of $p$ elements.

1. Write $D_a=T_a-I$ for the forward difference. If $p=2$, then $D_a^2=-2D_a$, so $D_a^4=-8D_a$ and $D_a^2D_b^2=4D_aD_b$. If $p=3$, then $D_a^3=-3T_aD_a$, so $D_a^3D_bP=0$ gives $3D_aD_bP=0$ and then $9D_aP=0$. Thus $P=A/M$ for an integer lift $A$ with $A(0)=0$, and $A$ modulo $p$ is a linear form $L$. [Residues.lean](Residues.lean) verifies the mixed-difference argument on integer lifts.
2. For each $t=0,\ldots,p-1$, let $j_t$ be the representative of $L-t$ in $\{0,1\}$ or $\{-1,0,1\}$ respectively. Each $j_t/M$ has vanishing fourth differences. The one-variable checks in Lean suffice by composition with an affine map. In the ternary case the centered digit is the ordinary digit of $L-t+1$, minus one.
3. Hence $Q_t=P-(t+j_t)/M$ is still cubic, with values in quarters for $p=2$ or thirds for $p=3$. In the latter case it is a classical polynomial divided by three. Indeed the reduced polynomial over the field has individual degrees at most two. If a highest-degree monomial had degree at least four, differentiating in its coordinates with those multiplicities would leave its nonzero coefficient times a product of nonzero factorials. All other monomials vanish, a contradiction.
4. Let $z_t=\mathbb E_x f(x)e(-Q_t(x))$. Average $e(-t/M)z_t$ over $t$. At each $x$ the representatives run through the same set exactly once. The triangle inequality therefore gives

$$\max_t |z_t|\ \ge\ \kappa_p\,|\mathbb E_x f(x)e(-P(x))|,\qquad
\kappa_2=\cos(\pi/8),\quad \kappa_3=\frac{1+2\cos(2\pi/9)}3.$$

The constants are sharp. On one coordinate take $f(x)=e(|x|/M)$ with $|x|$ the ordinary digit. Its norm is one by [the converse][converse]. Against any allowed narrower phase, the $p$ summands are distinct $M$th roots, one per residue class modulo $p$ in their exponents. The largest possible sum in magnitude uses consecutive vertices. Project onto the direction of the sum and take the $p$ largest projections. Consecutive vertices realize the bound already against the constant phase. Padding with unused coordinates gives the same obstruction in every positive dimension by conditioning on those coordinates.

For $p=3$ and any fixed positive exponent $C$, choose $\kappa_3^{1/C}<\delta<1$. This would refute the **uncapped** claim. The actual cutoff absorbs either constant loss by increasing the exponent by one. In characteristic two this argument only reaches quarter phases. [Upstream][twofails] separately rules out a uniform positive correlation guarantee with ordinary binary cubics.

## Does a random function pass with probability exactly $1/p$?

The [paper][test] says “about” and the [project][scope] leaves this remark informal. The exact finite expectation differs. Let $N=p^n$ for odd $p$ and sample the values of $F$ independently and uniformly. Write $q$ for the probability that the chosen directions make the fourth difference zero **for every table**. Otherwise it is a nonzero linear functional on the random table and is uniform. Thus

$$\mathbb E_F\Pr[\text{pass}]=\frac1p+\left(1-\frac1p\right)q,\qquad
q=1-(1-1/N)^4+\mathbf1_{p=3}\frac{(N-1)(24N-64)}{N^4}.$$

To check this, represent translations by the group algebra $\mathbb F_p[y_1,\dots,y_n]/(y_i^p)$ with $y_i=T_{e_i}-1$. This presentation follows from $T_{e_i}^p=1$ and matching the dimensions. Translations on all functions are linearly independent, as seen on the indicator of zero. Any zero direction forces a pass. For nonzero directions the lowest possible term is the product of four linear forms. It survives for $p\ge5$.

For $p=3$, rank at least three gives a surviving term by taking three directions as basis vectors and multiplying by the nonzero fourth form. Three directions on one line force zero because $(T_a-1)^3=0$. In a plane choose two directions as a basis. For remaining vectors $(a,b),(c,d)$ the only degree-four coefficient is $ad+bc$ and higher terms vanish. Besides the triple on one line, the other zero case uses all four lines of the plane. Counting ordered tuples gives

* $(N-1)(16N-40)$ with at least three on one line, from $(N-1)/2$ lines and $16+4\cdot8(N-3)$ choices per line.
* $8(N-1)(N-3)$ using four distinct lines in one plane, from $(N-1)(N-3)/48$ planes and $4!\,2^4$ choices per plane.

This finite effect is large for two ternary coordinates. **Every one of the 13,122 noncubic functions passes with probability $409/729$ and agrees with its closest cubic on exactly $8/9$ of inputs.** The 6,561 cubics pass surely. The [checker](tests.py) reconstructs the cubic subspace, verifies that it is the kernel of the sum of all table entries, and checks each nonzero fourth-difference functional is a multiple of that sum. Changing one entry then gives exact nearest agreement. The mean over all tables is $1547/2187$. For fixed odd $p$, $q$ tends to zero. The identity expressing the excess over $1/p$ as $p^{-1}\sum_{t\ne0}\|e(tF/p)\|_{U^4}^{16}$ also makes the excess nonnegative for every table, so convergence in probability follows by Markov’s inequality.

The [test proof][proof] needs no calibration to a random table. It uses the excess above $1/p$, extracts a nonzero frequency and [invokes the inverse theorem at $\varepsilon/2$][cor]. The selected frequency is invertible, and the additional power of $\varepsilon$ is valid since $\varepsilon\le1-1/p$. The small dimensions and even $n=0$ fit the statement.

## Evidence and limitations

```sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Residues.lean | diff -u Residues.log -
python3 -B tests.py | diff -u tests.log -
```

The [Lean log](Residues.log) covers the residue and lift calculations. The [Python log](tests.log) covers exact direction counts, the rotation choices and the two smallest cases with a codimension-one cubic space. The complex averages, general count and interpretation are by hand. No full upstream rebuild or independent proof of the main inverse theorem is claimed.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/intro.tex#L17-L31
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Statements.lean#L14-L33
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Definitions.lean#L19-L47
[integrate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/cubic.tex#L57-L66
[symm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Forms/Symmetry.lean#L111-L123
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/InverseU4.lean#L77-L93
[binary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/InverseU4.lean#L100-L106
[quarter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/intro.tex#L35
[converse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Converse.lean#L77-L85
[twofails]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Nonclassical.lean#L76-L89
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/intro.tex#L37-L46
[scope]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/README.md#L51
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/CubicTest.lean#L49-L66
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Main.lean#L57-L76
