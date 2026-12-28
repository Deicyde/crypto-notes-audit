# Note 146 · Can arbitrary weights hide the cost of the direct inputs?

**Theorem 1.1 survives.** We independently recovered the lower bound using a deterministic approximation before the final random shift. In fact, if a size-$s$ circuit has advantage $\alpha>0$ on uniform pairs of $n$-bit inputs, $n\ge1$, then for one absolute $c>0$,

$$
c\,n^{1/4}\ \le\ \alpha^{-6}\log_2(2/\alpha)\,\log_2^3(2s).
$$

This removes $n$ from both size logarithms in the [paper][paper] and [formal statement][statement]. The exponent $1/12$ for fixed advantage is unchanged. We assume the upstream [probabilistic sign-rank bound for all lengths][sign], proved from the [polynomial existence theorem][main]. The argument checks the reduction to that bound. It does not independently prove the sign-rank theorem.

## Where a mistake could matter

The [output gate][model] can read all $2n$ raw inputs even when no hidden gates are present. The [paper][proof] simulates the raw inputs as extra gates, changes the output weights to integers and uses random equality tests. [Lean][matrix] takes the same broad route with [different bounds][budget]. The rank, the maximum entry and the advantage must all hold for the same distribution. A few unbounded entries would invalidate the application.

Write $N=2^n$ and $s-1$ for the number of hidden gates. Every such circuit can be written as

$$
h_i(x,y)=[a_i(x)\ge b_i(y)],\qquad
f(x,y)=\left[u(x)-v(y)+\sum_i \lambda_i h_i(x,y)\ge0\right].
$$

Separate the weights by party and absorb each threshold into the right-hand score. This includes negative weights, repeated scores and equality at the threshold. The following argument allows **arbitrary real functions** for all the one-party scores. In particular their descriptions need not be short.

## From uniform accuracy to a bound on the length

Set $q=\lceil 2s/\alpha\rceil$. For each hidden gate sort Bob's strings by increasing $b_i$, resolving ties in a fixed order. In a row $x$ the gate accepts a prefix of length $k$. Use consecutive bins of width $w=\lceil N/q\rceil$, with a possibly shorter last bin. Round $k$ down to $w\lfloor k/w\rfloor$. This loses at most $w-1<N/q$ columns per row and introduces no new ones. Each resulting bit matrix has at most $q$ distinct columns and thus real rank at most $q$.

To bound $n$, group Bob's strings by the vector of all hidden bin numbers. **Within each nonempty group**, all rounded hidden bits are fixed for a given $x$. The output is now another prefix test in the order of $v(y)$. Apply the same rounding with the group's own size in place of $N$. Summing over groups loses at most $N/q$ further entries per row. Including the hidden gates, at most $sN/q\le\alpha N/2$ entries per row have changed. This second approximation has at most $q^s$ distinct columns. Grouping first is essential to this argument. The hidden bits can vary along a global ordering by the output score.

Write $H_{xy}=(-1)^{x\cdot y}$, and $F_{xc}\in\{1,-1\}$ for the final prediction in column class $c$, using $+1$ for zero. Its signed agreement with $H$ is at least $\alpha N^2$. By [Walsh orthogonality][orth], the sums $D_{xc}=\sum_{y\in c}H_{xy}$ satisfy $\sum_{x,c}D_{xc}^2=N^2$. Cauchy–Schwarz gives

$$
\alpha^2 N^4\le\left(\sum_{x,c} F_{xc}D_{xc}\right)^2\le N^3 q^s,
\qquad \alpha^2 2^n\le q^s.
$$

## Keeping both the rank and the entries small

Return to the first approximation, with only the hidden bits rounded. Call them $T_i$. It still has agreement at least $1/2+\alpha/2$. Using all $q^s$ column types as the rank bound here would lose the desired result.

Hold the output labels fixed. Require the score $u_x-v_y+\sum_i\lambda_i T_i(x,y)$ to be at least one on the ones and at most minus one on the zeros. These constraints are feasible. Add a sufficiently small positive constant to every $u_x$ to resolve ties without changing any zeros, then scale up. There are finitely many pairs. Retain a maximal independent set of columns of the constraint matrix and set dropped coefficients to zero. This preserves its column space and hence feasibility.

A feasible point with a full set of independent tight rows exists. Otherwise take a direction annihilating the tight rows. Some other row changes because the retained columns are independent. Choose the direction's sign to decrease one slack and move until the first new equality. Its row increases the rank. Repeat.

Put $K=2N+s$. On the resulting square system, Cramer's rule gives integer weights of magnitude at most $K^s$ after scaling by the absolute determinant. Here is why the exponential number of score variables is harmless.

* Before multiplying rows by their output signs, the $u,v$ columns form an oriented incidence matrix. Each square minor is $0$ or $\pm1$. Expand along a row with at most one nonzero, or, if every row has both entries, use the all-ones vector in the kernel. Column deletion and row signs preserve this bound.
* A Cramer numerator has at most $s$ other columns, counting the replacement column of ones. Expand successively along them. Each has entries of magnitude at most one and at most $K$ choices of row. The remaining incidence minors give the claimed bound. The denominator is a nonzero integer, so scaling preserves the unit margins.

Negate the resulting integer score matrix to match the Walsh sign convention. Its rank is at most $R=(s-1)q+2$ by summing the hidden matrices and the two one-party terms. Every absolute entry lies between one and $(s+1)K^s\le K^{s+1}$. This argument covers $s=1$ too.

Apply the [uniform shift][shift] to this single matrix. Permuting rows and columns and multiplying them by signs preserves both bounds. At each fixed position the translated pair is uniform, so its sign is correct with probability at least $1/2+\alpha/2$. This is the required gap $\gamma=\alpha$ at $p=1/2-\alpha/2$. No accuracy guarantee for a fixed entry before the shift is needed.

## Uniform constants and a test of the order of operations

Take $D=\max(2s,\lceil1/\alpha\rceil)$. Then $q\le D^2$ and

$$
2^n\le D^2 q^s\le D^{2+2s}\le 2^{D(D+2)}.
$$

Consequently $n\le D(D+2)\le D^4$. Since $2+s\le2^D$, we can take $B=(s+1)(n+D)$ in the entry bound $2^B$. We have $2\le B\le D^5$ and $2R/\alpha\le D^5$. For $\alpha\ge1/(2s)$ the [sign-rank inequality][sign] now costs at most $125\log_2^3(2s)$ for its last three logarithmic factors. Otherwise $n^{1/4}\le D\le2/\alpha$ and the stated result is immediate with $c\le1/2$. One constant works in both cases.

A concrete check explains why the deterministic approximation must be shifted. At $n=9$ let the hidden gate test $|x|+|y|\ge10$ in Hamming weights and let the output copy it. This two-gate circuit is correct on 133,564 of 262,144 pairs, so $\alpha=623/65536$, $q=421$ and $w=2$. For $x$ with just its low bit set and $y$ all ones the correct answer is one. The accepted prefix has length one and rounds to zero. Exactly ten correct predictions are lost overall. The source's [random comparisons][hash] have their own pointwise error guarantee. This example tests the independent argument.

[Columns.lean](Columns.lean) checks the prefix arithmetic, class energy and correlation for any orthogonal sign table, and the numerical length and entry bounds. The circuit translation, grouping, integer representation, shift and logarithm deductions are written proofs. The [finite check](buckets.py) tests 1,073,152 prefix parameters and all column partitions through $N=8$ for powers of two. It also classifies all 4,096 combinations of two binary hidden tables and one output table on a two-by-two grid. The independent check uses the alternating sum, which vanishes precisely on additive two-by-two matrices. One hidden column with nonzero alternating sum completes the span. Otherwise the two checkerboard signs are the only impossible margin patterns.

Compare [eight Lean reports](Columns.log) and the [exact counts](buckets.log). Run from this directory with the pinned Mathlib dependencies on LEAN_PATH. The replay used cached dependencies and did not rebuild Note 146.

    lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Columns.lean
    python3 -I -B buckets.py

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/tex/intro.tex#L5-L19
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/Statements.lean#L24-L36
[sign]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/SignRank.lean#L45-L53
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/Main.lean#L52-L77
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/Definitions.lean#L35-L55
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/tex/threshold.tex#L119-L142
[matrix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/CircuitMatrix.lean#L52-L89
[budget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/Circuits.lean#L68-L98
[orth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/Hadamard.lean#L46-L56
[shift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/Hadamard.lean#L109-L135
[hash]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/Comparison.lean#L65-L93
