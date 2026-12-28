# Note 210 · At which primes can the cap on the norm be removed?

The [earlier one-variable example](../../v1-audit/210/README.md) rules out dropping the cap in Theorem 1.1(a) at $p=3$. **Three is the only exceptional prime** for the two witness classes in Theorem 1.1. The bounds extend to $0<\delta\le1$ after increasing the exponent at every other prime. At three a prefactor $\kappa_3=(1+2\cos(2\pi/9))/3$ suffices on the entire interval and is optimal. Taking arbitrary circle-valued cubic phases works with prefactor one at every prime. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/intro.tex#L17-L31) and [both Lean predicates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Statements.lean#L14-L26) require $\delta\le1/2$, and agree on the witness type and the order of the quantifiers. **The theorem survives.** The exponent may still depend on the prime.

[The final proofs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Main.lean#L40-L55) convert bounds in powers of $p$ into a bound in powers of $\delta$. [The conversion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Background/Averages.lean#L125-L137) uses the cap to get $r=-\log_2\delta\ge1$. At norm one the loss from a fixed change of scale can no longer be absorbed by changing an exponent. We check this step independently by proving an estimate that tends to one with the norm, first for arbitrary circle-valued phases with vanishing fourth differences. The exponent conversion away from one still uses Theorem 1.1.

## A dimension-independent calculation at the endpoint

Let $t=\|f\|_{U^4}$ in the [source normalization](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Definitions.lean#L19-L47) and $E=1-t^{16}$. Write $\Delta_A$ for a product of multiplicative differences in the tuple of directions $A$. For $|f|\le1$, replace $f$ by its unit phase $u$, choosing one at zero. Then $\mathbb E|f-u|\le E$, since the average of the product over the cube is at most the average magnitude at one vertex. Also $\eta=1-\|u\|_{U^4}^{16}\le2E$. Indeed the original cube product is $r z$ where $0\le r\le1$ and $z$ is the unit cube product. Pointwise $1-\Re z\le2(1-r\Re z)$. The means are real and nonnegative by averaging over the base and last direction to get a mean square.

For a triple of directions $A$ choose $\lambda_A$ minimizing $\|\Delta_A u-\lambda_A\|_2$ over unit constants, with normalized $L^2$ norm. This squared distance is $2(1-|\mathbb E_x\Delta_Au(x)|)$. Its average over $A$ is at most $2\eta$. We need the same bound up to a factor on **each** triple. Split each fixed direction $h$ independently as $v+(h-v)$ with uniform $v$. Repeatedly use
$$
\Delta_{a+b}u(x)=\Delta_a u(x+b)\Delta_b u(x).
$$
The original third difference is a product of eight translates of third differences. Each direction triple on the right is marginally uniform. For each splitting use the product of the eight approximating constants. The error in $L^2$ is at most the sum of the eight errors by telescoping, and translation preserves the norm. Equivalently the best error is subadditive in each variable. In each variable it is bounded above by twice its average. Averaging over the splittings and applying Cauchy–Schwarz gives a uniform error $\rho=8\sqrt{2\eta}\le16\sqrt E$ for the best constant at every triple.

## Rounding to exact multilinear phases

The following step treats $r=3,2,1$. Assume every $r$th difference of a unit function $v$ is within $\rho\le1/100$ in $L^2$ of a phase $\lambda_A$. The closest phase is unique since the mean is nonzero. Choose these phases, so the array is symmetric. The displayed difference identity and the triangle inequality give multiplicative defect at most $3\rho$ in every single argument, measured in complex distance.

Write $\lambda_A=e(t_A)$ with $e(t)=\exp(2\pi i t)$ and $t_A\in\mathbb R/\mathbb Z$. Hold all arguments except the first fixed. Measure angles in turns. For each pair take
$$
d(a,b)=\frac{1}{2\pi}\arg\big(\lambda_a\lambda_b/\lambda_{a+b}\big)\in(-1/2,1/2].
$$
We have $|d|\le B=3\rho/4$, since the chord length is at least four times the absolute value in principal turns. The identity
$$
d(a,b)+d(a+b,c)=d(b,c)+d(a,b+c)
$$
holds over the reals. The difference is an integer of magnitude at most $4B<1$. Put $\beta(a)=\mathbb E_c d(a,c)$. Averaging gives $d(a,b)=\beta(a)+\beta(b)-\beta(a+b)$. Hence $u_a=t_a-\beta(a)$ is additive in the first argument. Its correction has size at most $B$ in turns and $2\pi B\le5\rho$ in chord length.

Any additive map to the circle admitting lifts in $[-b,b]$ everywhere with $3b<1$ must vanish. Each defect of its lift is an integer of magnitude less than one. This makes the lift additive over the reals and hence zero on the finite group.

In each other argument the additivity defect of $u$ is additive in the first argument, with lifts of size at most $B+3B$ from the original defect and three corrections. It vanishes since $12B<1$. Now the difference under any permutation is additive in the first argument with lifts bounded by $2B$, so also vanishes. Thus $u$ is symmetric and additive in each argument. Its values are killed by $p$ and correspond to field elements under $a\mapsto |a|/p$ modulo one. We have
$$
\|\Delta_Av-e(u_A)\|_2\le6\rho
$$
uniformly. In characteristic two at order three, $\Delta_{a,a,b} v=\Delta_{a,b,b}v$ since the additive differences on the phase satisfy $D_a^2=-2D_a$. The closest constants agree. The two corrected values differ by a multiple of half a turn of size at most $2B<1/2$. Thus $u(a,a,b)=u(a,b,b)$ exactly.

## Integration and iteration

For $p\ge5$, integrate the symmetric $r$-linear form on the diagonal by dividing by $r!$ in the field and embedding in the circle. This also works at $p=3$ for $r<3$. At three for $r=3$, expand in coordinates. For each unordered multiset of three indices other than a triple repetition, take its monomial times the specified tensor coefficient divided by the product of its multiplicity factorials in the field. For the $iii$ entry $c_i$ use $-c_i |x_i|/9$ modulo one, with ordinary digits. Indeed $D_1^3=-3T_1D_1$ on a ternary coordinate, so its third difference at three unit steps is $c_i/3$ modulo one and is constant. The digit term depends on just one coordinate. Its third difference is constant for any steps by splitting them into unit steps, and so the third derivative is trilinear. Checking it on basis vectors therefore suffices.

At two, for every support of size $j$ take the product of its ordinary input bits divided by $2^{r-j+1}$, times the coefficient on that support. This coefficient is well defined by symmetry and, in the only ambiguous case, the repeated-direction identity. On a basis tuple of order $r$ only a matching support contributes modulo one, giving its coefficient divided by two. Each repeated difference on a bit contributes a factor of $-2$ and each first difference of that bit is $\pm1$. More explicitly, suppose the tuple uses $k$ different coordinates. A direction outside the monomial's support annihilates it. If all directions are inside, the power of two remaining after division is $2^{r-k}/2^{r-j+1}=2^{j-k-1}$. The unused bits are still integer factors. Strict containment gives an integer, while equality gives a signed half modulo one for coefficient one. This proves constancy for basis tuples and hence for general directions by splitting into unit steps.

Divide $v$ by that polynomial phase. For every tuple of $r-1$ directions let $w$ be the resulting difference. Averaging over one further direction $a$ gives
$$
2(1-|\mathbb E w|^2)=\mathbb E_a\|\Delta_a w-1\|_2^2\le (6\rho)^2.
$$
Thus the next lower order is within $6\rho$ of a constant in $L^2$. If $1-\delta\le2^{-36}$ and $t\ge\delta$ then $E\le16(1-\delta)\le2^{-32}$. The input errors to the three rounding steps are at most $16\sqrt E,96\sqrt E,576\sqrt E$, all below $1/100$. At the end we are approximating the corrected function itself by a constant. Multiplying the phases adds their exponents and preserves the fourth-difference condition. A global unit constant can be dropped because the correlation uses magnitude. Using $2(1-|\mathbb E w|)$ for the squared error at the last step and paying $\mathbb E|f-u|\le E$, the final phase has correlation with $f$ at least
$$
1-(3456\sqrt E)^2/2-E\ \ge\ 1-95\,551\,504(1-\delta).
$$

## Returning to the two original witness types

This gives a circle-valued cubic at every prime. For primes at least five it is classical, and at two it has exactly the required witness type. At three use the sharp conversion in the earlier review for the prefactor. At two the same earlier review gives a loss of $\cos(\pi/8)$ if one further restricts the values to quarters. The [formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Statements.lean#L21-L26) imposes no such restriction, and [ordinary binary cubics do not suffice](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Nonclassical.lean#L81-L92). On the rest of the interval use the original theorem at $\min(\delta,1/2)$. This already gives the required witness type with no loss on that part of the interval. If its exponent was $C$, a single exponent $2^{36}(C+1)$ suffices everywhere. The real inequality follows from $(1+N(1-\delta))\delta^N\le1$ for $N=2^{36}$. [Cap.lean](Cap.lean) checks this transfer against the actual witness predicates assuming the displayed estimate. The odd-prime transfer needs the classical near-one estimate, so only applies directly to arbitrary bounded inputs when $p\ge5$.

There is a useful distinction at three. The [test corollary](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/intro.tex#L40-L46) uses only third-root inputs $f(x)=\omega^{tF(x)}$ at this prime. For these inputs the cap can be removed with **no prefactor**. Write our circle polynomial after subtracting its value at zero as $A/9$, where $A\bmod3$ is linear by the [earlier residue argument](../../v1-audit/210/README.md). If this linear form is nonzero, the exponents of $f(x)e(-A(x)/9)$ modulo nine are uniformly split among the three residue classes modulo three. Match the three equal-sized fibers arbitrarily into triples, one from each fiber. Each triple consists of three distinct ninth roots whose mean has magnitude at most $\kappa_3$ by the same projection argument. This contradicts the near-one estimate, which exceeds $0.998$ throughout that range. So the form vanishes, giving a classical cubic. The [actual deduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Main.lean#L57-L75) already uses $\delta=\varepsilon/2$, within the stated cutoff. This distinction causes no gap in Corollary 1.2.

## How tight is the near-one comparison?

One can strengthen the endpoint statement for the circle phases (and the same witnesses at two and at primes at least five). Let $g=f$ times the conjugate of the phase just found, write $\alpha=\mathbb E g$ and $v=g-\alpha$, and let $\sigma^2=\mathbb E|v|^2\le1-|\alpha|^2$. The norm of $g$ is $t$. Expand the 16 cube factors about their means. Terms with one, two or three centered factors vanish, since any three distinct cube vertices are affinely independent over every prime field. A third point on a line between two different binary vertices would have to use a scalar zero or one by examining one differing coordinate.

For every term with $j\ge4$ centered factors, bound $j-4$ of them by two and pair the other four into two pairs. Cauchy–Schwarz between the pairs and independence within each pair give an absolute bound $2^{j-4}\sigma^4$. Thus
$$
0\le t^{16}-|\alpha|^{16}\le 3^{16}(1-|\alpha|^2)^2.
$$
The lower bound is the [direct correlation inequality](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Converse.lean#L83-L96). In the linear estimate take $\delta=t$. For $|\alpha|\ge1/2$, the left difference of powers is at least $2^{-15}(t-|\alpha|)$ and $1-|\alpha|^2\le 2(1-|\alpha|)$. It follows that the best correlation lies between $t-O((1-t)^2)$ and $t$ as $t$ tends to one. All these constants are independent of the prime and dimension. The scaled constant function shows why unit slope is necessary.

## Replay and scope

With Lean 4.34.1, use the pinned checkout and the corresponding built Mathlib and Note 210 modules. For example, in an environment with the paper's Lake dependencies available, run the following from this directory, setting `repo` to the absolute path of that checkout.

```sh
here=$PWD
cd "$repo/notes/000017-index-of-encryption-and-complexity-notes"
lake build GowersFour.Statements
lake env sh "$here/replay.sh" "$repo" > "$here/replayed.log"
cmp "$here/verified.log" "$here/replayed.log"
```

The [script](replay.sh) checks the revision and source edits, then recompiles the five audit files in a fresh directory against the supplied dependencies. Our run used a cached Mathlib and the original modules built from the pinned source. The [combined transcript](verified.log) contains 27 Lean axiom reports and the [exact finite tests](check.py).

* [Rounding.lean](Rounding.lean) proves the uniform bound from subadditivity, the lifted identity, averaging, correction and rigidity. [Slots.lean](Slots.lean) and [Circle.lean](Circle.lean) prove the simultaneous correction in the actual circle, including symmetry and the characteristic-two identity.
* [Bounds.lean](Bounds.lean) checks the pointwise normalization inequalities, the passage from mean square to a uniform bound, and the numerical error and slope estimates given the inequalities used above.
* [Cap.lean](Cap.lean) imports the original statements. It proves the exponent transfer from the original predicates and a near-one estimate. The estimate is an explicit hypothesis. The complex norm bounds, integration in arbitrary dimension, moment expansion and conversion at three are written arguments. We did not rebuild the full inverse theorem.
* The [finite log](check.log) covers all 332 admissible tensors of orders one to three on the spaces of sizes eight, nine and five, plus 14 basis tensors in larger spaces. It includes the ternary sign check, a large-defect example that wraps by one turn, exact cube averages and translated splittings. The correction tests use constructed arrays. They do not compute the nearest phase in general.
