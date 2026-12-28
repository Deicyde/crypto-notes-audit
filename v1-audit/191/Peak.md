# Note 191 · Could clearing denominators also decide exact membership?

**The target has denominator eight on every input. The smallest intermediate denominators needed to reach it have no computable upper bound.** This applies to the original rational alphabet of [Theorem 1.2][formal], with the letters and the order from the paper. Even allowing any successful factorization does not help. We also determined exactly which multiples of the target numerator occur in the integer semigroup used for Theorem 1.1.

This tests the [paper's explanation][boundary] of why passing to integers preserves the zero and projective tests but loses the exact membership test. Neither theorem fails. In particular, the denominator-eight result does **not** allow a decision procedure to try a computably bounded list of candidate positive integer multipliers.

## Which words have to be checked?

Use the [paper's primes and scales][labels]. Write $p=\prod_{j=1}^4 p_j$, $A=p^8$, $B=\prod_{j=1}^4p_j^{8j}$ and $C=A^7/B$. Thus $\mu(x,y)=A^xB^y$ and $\kappa_i=2^{3-i}p^{4+i}$. Fix input $n$ and put $N=2^n$. Denominator always means the least positive integer clearing all entries. Products and prefixes here follow the action order, so a new factor multiplies on the left.

Remove the two [integer wrappers][wrap] from the target by multiplying on the left by $U_{-\mathrm{Left}}$ and on the right by $U_{\mathrm{initial}}$, using vertex numbers in the subscripts. This preserves denominators in both directions. Substituting the first and last edges into the [definition of $T$][data] gives

$$
\begin{pmatrix}
p^3 C^N/8 & -16\kappa_3 C^N\\
0 & 1
\end{pmatrix}.
$$

Here $C=\prod_j p_j^{8(7-j)}$ is an odd integer. Hence $\operatorname{den}(T)=8$ and $\operatorname{num}(T)=8T$ for every $n$, including nonhalting inputs.

Suppose a rational word has product $W$ proportional to $T$. Then $u^\top Wv=0$ by the [target identity][target]. Crucially, the [formal converse][order] is about **that very list of edges**. Give each letter any realizing edge. Adding the initial and final moves must produce a balanced complete path. Thus the original machine halts. Moreover every such path gives $W=T$ by the [path formula][labels] and [forced displacement][end]. This also applies if a product of the individually cleared letters is proportional to $T$, by [undoing each nonzero scalar][clear].

Suppose the machine halts after $t$ operations. The [initial and halting states differ][machine], so $t\ge1$. Write $N=N_0<N_1<\cdots<N_t$ for the successive vertical heights in [the walk][walk], $H=N_{t-1}$ for the last height before an operation, and $F=N_t$ for the final height.

The [edge tables][table] and determinism force every phase-zero move, as in the [earlier word classification](../../decision-problems/OneEntry.md#what-all-successful-words-look-like). The first switch goes up one. The downward sweep takes $F+1$ steps, erasing the vertical marks. The rightward sweep takes $7H+j$ steps for some $j\ge0$, since it must erase the last horizontal mark. The leftward return takes $7(H-N)+j$ steps, since the last move starts at $(7N,0)$. The $j$ extra outward steps are unmarked. Every such $j$ works.

## The exact price of clearing the letters

For the fixed integer alphabet obtained by [taking each numerator][fixed], we get the following complete list of **positive integers** $s$ for which $s\operatorname{num}(T)$ belongs to its semigroup.

* On a nonhalting input the list is empty.
* On a halting input the list consists exactly of
  $s=B^{F+1}A^{7(H-N)}A^j$ for $j=0,1,2,\ldots$.

Indeed the translations of the unwrapped affine letters are integral. Every phase-zero move has integral multiplier by the four positive heights. The three switches have denominator two each, since the extra factor on the first one is $B$, which is odd. The down, right and left loops have denominators $B,1,A$ respectively. Unimodular wrappers preserve those denominators. The product of the clearing factors is therefore $8B^{F+1}A^{7(H-N)+j}$. Dividing by the target's denominator eight proves the formula. In particular, the numerator alone **never** belongs to that integer semigroup, even for a halting input. Extra travel only increases the multiplier.

## Intermediate fractions really are necessary

One possible objection is that the large scalar could just be an artifact of clearing each letter separately. Reduce the fractions after every step instead. On **every** successful word, put $D=p^{56H-5}$. Then

| Quantity | Exact value |
|---|---:|
| Largest reduced denominator of the [actual register][reg] in Corollary 5.5 | $D$ |
| Largest denominator of a rational inner matrix prefix | $2D$ |
| Least common multiple of all those prefix denominators | $8D$ |

Both maxima occur at the end of the down sweep, immediately before the second switch. At that instant the walk is at the origin. In the path formula the remaining vertical contribution is the original $17$ reduced by $16$ at height $N$. All horizontal marks remain. The register is

$$
\kappa_1\left(B^{-N}+16\sum_{i=0}^{t-1} A^{-7N_i}\right).
$$

After multiplying the parentheses by $p^{56H}$, the last horizontal term gives $16$. Every earlier horizontal term is divisible by $p$, and so is $p^{56H}/B^N$ since $B\mid p^{32}$ and $1\le N\le H$. As $\kappa_1=4p^5$, the register has the form $4(16+pz)/D$ with $z$ integral. No prime factor of $D$ cancels.

For an inner prefix ending at $(x,y)$ in phase $i$, the linear coefficient after removing the wrappers is

$$
a=\frac{p^i}{2^i}A^x B^{y-N}.
$$

Its affine map acts on the integral starting value $17\kappa_0$. Hence the matrix denominator is exactly the least common multiple of the denominators of $a$ and the current register. Indeed the constant coefficient is obtained by subtracting $17\kappa_0 a$ from the register. At the origin in phase one, the slope denominator is $2B^N/p$, whose odd part divides $D$. This proves the value $2D$ there.

To check maximality, all phase-zero prefixes are integral. In phase one, at height $y>0$, horizontal terms gain the factor $B^y$ relative to the origin. Vertical marks above $y$ have been erased except for the possible residual unit at $N$. The other vertical terms are integral, and the residual unit and slope have odd denominator dividing $B^N$. Thus the odd parts at these earlier positions divide $D/p$. In phase two the change of scale multiplies the register and slope by $p/2$, and the subsequent right steps multiply by $A$ and add integral translations. The odd parts again divide $D/p$. In phase three all horizontal marks have gone and $x\ge7N$. The register equals $\kappa_3 A^x/B^N$, an integer, and the slope has denominator eight. These bounds give both maxima and the common multiple in the table.

Finally $H\ge t$ by strict growth of the positive heights. Both $D$ and the minimum integer multiplier exceed $t$. For the [fixed machine with undecidable halting set][fixedmachine], a total computable bound on either quantity, even one required to work only on halting inputs, would decide halting by simulation up to that bound. The target is computable from $n$, so giving the proposed bound the target or its size as input cannot help. This conclusion concerns the fixed construction and the stated denominator strategy.

## Replay and limitations

[Peak.lean](Peak.lean) checks the divisibility of the earlier contributions, the reduced denominator test, the joint clearing condition, the return count, the product of scales and the growth bounds. [Nine axiom reports](Peak.log) use only standard axioms. The interpretation on paths, matrix identities and undecidability deduction above are written arguments using the pinned results.

[peak_words.py](peak_words.py) independently multiplies the wrapped numerator matrices, evolves the rational affine prefixes, and constructs the target from the first and last moves. [Fourteen examples](peak_words.log) exercise all six operations, both exits of the second zero test, and two overshoot lengths. For the [33-edge example][example] with the primes chosen by the script, $D$ needs 1,915 bits and the smallest scalar needs 11,268 bits. These tests use small machines, with no claim to simulate a universal machine. To reproduce, run Lean 4.34.1 with the pinned Mathlib environment on Peak.lean and Python 3.10 or later on peak_words.py with assertions enabled.

[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/Statements.lean#L17-L30
[boundary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/boundary.tex#L5-L7
[labels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L97-L116
[wrap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Matrices.lean#L47-L61
[data]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L118-L126
[target]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Reduction.lean#L19-L29
[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Order.lean#L210-L224
[end]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Walk.lean#L272-L275
[clear]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Denominators.lean#L52-L63
[machine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/machines.tex#L3-L11
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L81-L91
[table]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L34-L70
[fixed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo.lean#L54-L70
[reg]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Register.lean#L17-L34
[fixedmachine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo.lean#L25-L30
[example]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L93-L95
