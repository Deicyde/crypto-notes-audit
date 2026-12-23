# Note 195 · Exact limits for the trace chains and the irregular example

Use the [original matrix and congruence subgroups](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L35). Write $L=\lim_m\nu(N_m)$, $D_m=[H:N_m]$ and $t_j=[H:H\cap K_j]$. The following identities use the [one-degree improvement](Degree.md).

* If $q/p\ge4h$, then for **every** $m\ge2$ and $j\ge0$,
$$
\boxed{\quad \nu(N_m\cap K_j)=\frac{\nu(N_m)}{t_j}.\quad}
$$
The fixed-$j$ limits are exactly $L/t_j$. This covers every $p=2$ setting and the [choice $h=p^3$ used to prove the main theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L84-L91). Among all settings the numerical condition omits just $p=3,h=9$. We make no assertion of this identity for that remaining pair here.
* In **every** setting, for every positive integer $n$ there is a residual chain of subgroups normal in $H$ with limit $L/n$. The indices are powers of $p$ when $n$ is a power of $p$.
* For the [irregular 4,096-sheet example](Covers.md) with stabilizer $Y$, in its original setting $p=2,h=8$,
$$
\boxed{\quad \nu(Y\cap N_m)=\frac{2\nu(N_m)-1}{4096},\qquad
\lambda(Y)=\frac{2L-1}{4096}.\quad}
$$
Thus [the interval construction](Towers.md) applies from this particular prefix up to and including $(2L-1)/4096$.

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L118-L125) and [formal theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L114-L123) give upper and lower bounds for the fixed-$j$ limits. These identities strengthen them. They leave $L$ itself undetermined.

## 1. A rectangle of redundant equations at every congruence level

Let $A,B\subseteq\mathbb F_q$ with $|A|,|B|\le q-2d$, where $d=2h$. On the cover at $N_m$ give each row and column a polynomial of degree at most $d$ in its varying coordinate. Suppose the row and column values agree at every crossing except possibly over $A\times B$. **Then they agree everywhere.**

In fact, let $R-C$ denote the difference of the two values assigned to each point of the full cover. For any function $w$ on the points having degree at most $q-2-d$ on each line,
$$
\sum_{\text{points}}w(R-C)=0 .
$$
The sum against $R$ vanishes row by row, and the sum against $C$ vanishes column by column. Every polynomial of degree at most $q-2$ has sum zero over the field, including the constant term since the characteristic divides $q$.

Fix a point over $(a,b)\in A\times B$. By [the extension lemma](Degree.md), prescribe the value one at this point and zero at every other point of its fiber, then extend in degree at most $d-1$. Multiply by the Lagrange indicators for $a$ in $A$ and $b$ in $B$, in the respective base coordinates. On each line only one indicator varies. Its degree is at most $q-2d-1$, so the product has degree at most $q-d-2$ there. It is a legal $w$ and isolates the selected difference in the sum. Hence that difference is zero.

We will also use the opposite observation. If $|A|,|B|\ge d+1$, two solutions agreeing on all points above $A\times B$ agree everywhere. First interpolate the rows with second coordinate in $B$ from $A$. Then interpolate every column from $B$. This argument needs all points of the indicated fibers, so it works regardless of the matchings on the cover.

## 2. Computing a normalized nullity on a product

Use the [paper's free generators](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L94-L102) $\gamma_{ab}$ and take right actions on the sheets, using $Y\backslash H$ for a subgroup $Y\le H$. The crossing equation ties column sheet $g$ to row sheet $g\gamma_{ab}$ at $(a,b)$, as in the [matrix equation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L25-L35). An additional finite action on copy labels adds the same generator's permutation of labels to this match. For the trivial generators with a zero coordinate this position is unchanged.

Take the product of the transitive action on $Y\backslash H$ with that on $N_m\backslash H$. Its normalized nullity equals $\nu(Y\cap N_m)$, even without assuming transitivity of the product. Every orbit contains a pair $(Y,N_m g)$ and its stabilizer there is $Y\cap N_m$, since $N_m$ is normal. Thus all orbits contribute isomorphic systems. For nonnormal $Y$ this uses the [coset interpretation](Towers.md) of the matrix.

Suppose the added permutations are the identity off $A\times B$ with both sizes at most $q-2d$. By Section 1 each separate copy already gives a full solution at $N_m$ from its unchanged equations. If on some subrectangle of sizes at least $d+1$ the added permutation is constantly $\sigma$, then the solutions in copies $i$ and $\sigma(i)$ agree over the entire subrectangle. Each of those copies now satisfies the ordinary crossing equation too. The interpolation observation makes the two solutions equal everywhere. If these permutations generate a transitive action on $n$ copies, the product system therefore has dimension exactly $\dim S(N_m)$. Every common solution gives one such assignment. Dividing by $n D_m$ proves the factor $1/n$.

The product action in this case must itself be transitive. For any one orbit, its indicator gives constant line polynomials on each sheet satisfying every equation. The preceding argument makes it independent of the copy label. Each orbit projects onto the congruence action, so such an indicator is identically one. In particular the subgroup index is exactly $nD_m$.

## 3. The actual normal chains

For $Y=H\cap K_j$ the added permutations come from replacing each step by its [field trace](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Construction.lean#L75-L95). They are trivial unless both traces are nonzero. Thus $A$ and $B$ can each be the set of elements of nonzero trace. Their size $q-q/p$ is at most $q-2d$ precisely under the condition $q/p\ge4h$. This holds for $p=2$ since then $h\ge8$, for $p=3$ when $h\ge27$, and for $p\ge5$ since $h\ge p^2$.

On each pair of fixed nonzero trace classes the added permutation is constant. Each class has size $q/p\ge d+1$. These permutations generate the whole transitive action, since the $\gamma_{ab}$ generate $H$. Section 2 proves the first boxed identity, including the cases of one copy. In particular
$$
t_m\nu(N_m\cap K_m)=\nu(N_m)\longrightarrow L .
$$

In characteristic two, [the trace group calculation](Chains.md) gives $t_m=2^{\lceil\log_2 m\rceil-1}$ for $m\ge2$. On $2^\ell<m\le2^{\ell+1}$ the values of $m/t_m$ are a grid from $1+2^{-\ell}$ to $2$ in steps of $2^{-\ell}$. Hence the set of subsequential limits of $m\nu(N_m\cap K_m)$ is exactly **$[L,2L]$**.

For the second assertion choose any two subsets $A,B$ of the nonzero field elements of size $d+1$. Since $h\ge8$, $d+1\le q-2d$. Map each generator on the rectangle to $1\in\mathbb Z/n$ and all other generators to zero. Freeness gives this onto homomorphism and its kernel $Y_n$ is normal in $H$. Section 2 yields $\nu(Y_n\cap N_m)=\nu(N_m)/n$. The intersections descend with trivial intersection. Their indices are $nD_m$ by the transitivity argument, so they have $p$-power index for $n$ a power of $p$. This construction works also for $p=3,h=9$. It uses normality in $H$, which is the group of the matrix in [the definition of a residual chain](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/intro.tex#L7-L13).

## 4. The switched crossing in finding 55

Use $q=64,d=16$. The [original assignment](https://github.com/Deicyde/crypto-notes-audit/blob/1d382fee744437b2a8d66502da89a20c0635aa52/additional-checks/note195_ring.py) labels the field so that $A=B=\{1,\ldots,32\}$ excludes zero. No special choice of this labeling is necessary. On $n\ge2$ ring positions with $r$ copies use the following actions.

* On $A\times B$, advance the ring position by one and preserve the copy index.
* At $(33,33)$, preserve the position and apply an $r$-cycle to the copies only at position $1$.
* Elsewhere preserve both indices.

This transitive action has stabilizer $Y$. The example has $n=2048,r=2$. The original script uses left permutations. Passing to a right action inverts them. Number the copies cyclically so the chosen cycle adds one. Relabeling $(i,b)\mapsto(2-i,-b)$ reverses both turns while keeping the exceptional position $1$ fixed, giving the displayed right action up to the choice of base sheet. A change of base sheet conjugates $Y$ and leaves the normalized nullity at $Y\cap N_m$ unchanged by normality of $N_m$.

In its product with $N_m\backslash H$, each position different from $1$ in each copy separately gives a full solution at $N_m$, by Section 1. Consecutive such positions have identical solutions by Section 2. Removing position $1$ from the cyclic order leaves one path, so all these solutions in copy $i$ are a single function $f_i$. For $n=2$ this simply means there is one such position.

At position $1$ the rows with labels in $B$ are forced to agree with $f_i$ by the incoming matched crossings from the preceding position at all first coordinates in $A$. The columns with labels in $A$ are forced by the outgoing matches to the next position at all second coordinates in $B$. Every other row is now forced from these columns, and every other column from these rows. The exceptional crossing has neither label in the two sets, so it has not been used.

It remains exactly to identify the values of the $f_i$ on the full fiber over $(33,33)$ along the cycle of copies. This statement accounts for the shift by $\gamma_{33,33}$ on the congruence coordinate, since the ordinary equation for each $f_i$ already incorporates that shift. Restriction of a solution to this fiber is onto by [extension](Degree.md), so these equalities impose precisely $(r-1)D_m$ independent conditions. Conversely any such tuple defines a solution. The product dimension and normalized nullity are
$$
r\dim S(N_m)-(r-1)D_m,\qquad
\nu(Y\cap N_m)=\frac{r\nu(N_m)-(r-1)}{nr}.
$$

The action on this product is transitive too. As before, the indicator of an orbit gives a solution with constant line polynomials. Each $f_i$ in that solution has constant line polynomials and is therefore constant on the connected congruence cover. The switched fiber identifies these constants across all $r$ copies. This proves the exact index $nrD_m$.

At $m=2$ the dimension on the original example is $2\cdot289-1=577$. At $m=3$ the [independent surface calculation](https://github.com/Deicyde/crypto-notes-audit/blob/9b374c012c8fa8f1f822c4aa6ea6e5bdc46f45d1/findings-62-65/Shift.md) gives dimension $12{,}489$ on $64$ congruence sheets. The product gives $24{,}914/262{,}144$ after normalization. Taking the limit gives the second boxed identity. No normality in $H$ was assumed for the switched example.

## Checks and scope

Run **python3 -B partial.py** and compare [partial.log](partial.log). [The calculation](partial.py) independently tests the redundancy in Section 1 at $m=3$ for the trace-one halves of $\mathbb F_{64}$. It checks the rank after deleting all $65{,}536$ crossing equations over this rectangle, and checks the resulting finite formulas. In [surface coordinates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Surface.lean#L65-L107) the $17\cdot64^2$ row monomials are $x^a y^b w^c$, $a\le16$, $b,c\le63$. Substitute $w=z+x^8 y$ with $z$ constant along each column. In the partial test require degree at most $16$ in $y$ both for trace-zero $x$ with all $y$ and for all $x$ with trace-zero $y$. On a trace-zero axis reduce modulo $X^{32}+X^{16}+X^8+X^4+X^2+X$, which has those $32$ distinct roots. On a full axis use $X^{64}-X$. Each column has at least $32$ known values, so its extension, if it exists, is unique. The script computes rank $57{,}143$ for the remaining tests on the row parameters, equal to the rank from the full grid. These binary ranks persist over the construction field.

The general proof uses the degree argument, not numerical extrapolation. All numbers use the original construction field before [prime-field expansion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L124-L125).
