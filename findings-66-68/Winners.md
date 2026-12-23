# Note 207 · A direct count of the million-bit winners

Among **symmetric** Boolean cube functions of degree at most $d$ over $\mathbb F_2$, for each $16\le d\le31$, exactly four maximize the [correlation with weight modulo three](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Definitions.lean#L45-L54) at $n=1{,}000{,}000$. All four have degree 16. Their signs $(-1)^{P(x)}$ at weight $w$ are

$$
f_s(w)=
\begin{cases}
+1 & (s-11w)\bmod32<16,\\
-1 & \text{otherwise},
\end{cases}
\qquad s\in\{2,13,18,29\}.
$$

This verifies the [Fourier calculation](Residues.md) independently by counting binomial mass modulo 96. The [upstream million-bit bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Statements.lean#L54-L57) apply to all polynomials. Whether a nonsymmetric polynomial beats these four is [open in the source](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/open.tex#L3).

## From a million bits to 32 signs

A symmetric polynomial of degree at most 31 has a unique multilinear representative with equal coefficients for all monomials of each size. On weight $w$ its value is $\sum_{j=0}^{31}c_j\binom wj$ modulo two. The binomial coefficients with $j<32$ depend only on $w\bmod32$, since $(1+z)^{32}=1+z^{32}$ over $\mathbb F_2$. Conversely, on weights 0 through 31 the binomial matrix is triangular with diagonal one, so every 32-bit table occurs. This also gives its exact degree by the last nonzero $c_j$, with degree zero assigned to the zero function. All 32 residues occur at this input length.

For a uniform input let $W$ be its weight and $\omega=\exp(2\pi i/3)$. Define

$$
p_j=\Pr(W\equiv j\bmod96),\qquad
V_r=\sum_{j\in\{r,r+32,r+64\}}p_j\omega^j,\qquad 0\le r<32.
$$

The modulus 96 records both residues simultaneously. For signs $t_r\in\{-1,1\}$ the correlation is the planar length $|\sum_r t_r V_r|$.

## Why 66 candidates cover every maximizer

Every $V_r$ is nonzero, as checked below. At a maximizing choice $t$, write $S=\sum_r t_r V_r$. Flipping just the $i$th sign cannot increase the squared length. Expanding $|S-2t_i V_i|^2\le|S|^2$ gives

$$
t_i\operatorname{Re}(\overline S V_i)\ge |V_i|^2>0.
$$

Thus each sign agrees strictly with the projection of its vector onto the direction of $S$. Rotate that direction until the first projection becomes zero, say at index $i$. Every projection that remains nonzero keeps its original sign. The new direction is perpendicular to $V_i$, so the remaining signs are those of the determinants $\det(V_i,V_j)$, up to a common reversal. This works in the positively oriented real basis $(1,\omega)$ as well, since changing basis multiplies every determinant by the same positive factor.

The program tries every $i$, both orientations, and both signs independently for every zero or numerically unresolved determinant. This **includes every optimizer**. Some extra candidates may be included. Only the pair $0,16$ is unresolved off the diagonal. Indeed $n$ is divisible by 32, so input complementation preserves each of these residue classes and sends $V_r$ to $\omega^n\overline{V_r}$ there, putting them on the same line. After removing duplicates the search has 66 sign tables. The program identifies the square-wave shifts only after generating those tables.

## Integer bounds on every comparison

Put $L=2^{22240}$. The program maintains 96 nonnegative integers $x_j$ with $x_j/L$ lower bounds on the current weight probabilities. Start with mass one at zero. Read $n$ in binary from left to right. To double the current input length, add two independent copies of its weight modulo 96, replacing each entry by

$$
\left\lfloor L^{-1}\sum_{a+b\equiv j\bmod96} x_a x_b\right\rfloor .
$$

For a binary digit one, append an independent fair bit by replacing each entry by $\lfloor(x_j+x_{j-1})/2\rfloor$, using indices modulo 96. Nonnegativity and downward rounding preserve the lower bounds. Since the true probabilities sum to one, the **entire missing mass** in scaled units is known exactly,

$$
E=L-\sum_j x_j=3079.
$$

Use the computed $x_j$ in place of $Lp_j$ to form $\widehat V_r=a_r+b_r\omega$, with integer coordinates because $\omega^2=-1-\omega$. Each coordinate has error at most $E$ and computed magnitude at most $L$. The sum of the Euclidean errors $|\widehat V_r-LV_r|$ over all classes is at most $E$ by the triangle inequality, since each missing mass contributes once with a unit phase.

* For each vector the program checks $a_r^2-a_rb_r+b_r^2>E^2$, proving $V_r\ne0$.
* Expanding the two products in a coordinate determinant bounds its absolute error by $4LE+2E^2$. Smaller or equal numerical magnitudes are treated as unresolved.
* For any sign table the computed and true scaled vector sums have lengths at most $L$ and differ by at most $E$. Their squared lengths therefore differ by at most $2LE$. A pairwise comparison has error at most $4LE$, or less than $2^{-22226}$ after dividing by $L^2$.

The four highest computed scores have the shifts displayed above. Even after subtracting the error allowance, the fourth squared correlation exceeds the fifth **among the 66 candidates** by more than $2^{-20178}$. This is enough to exclude every other global optimizer. The gap is not asserted for the fifth-ranked member of the entire set of $2^{32}$ tables.

## Why the tie is exact

Negating all signs preserves the norm and sends $s$ to $s+16$ modulo 32. Replacing $W$ by $n-W$ preserves its distribution and conjugates the complex sum up to the common factor $\omega^n$. Also $f_s(n-w)=-f_{31-s}(w)$ because $32\mid n$. These symmetries take shift 2 to the other three, proving equality without any rounding assumption.

The inverse binomial transform over $\mathbb F_2$ gives degree 16 for all four tables. The same four are therefore feasible at every degree bound from 16 through 31. Any additional optimizer at a smaller bound would also maximize at the bound 31, already ruled out.

## Reproduction

Run `python3 -B binomial96.py` with Python 3 and its standard library. The [program](binomial96.py) also compares the recurrence against direct binomial sums on four small inputs. The [expected output](binomial96.log) records the mass deficit, number of candidates, certified comparison and winning shifts.
