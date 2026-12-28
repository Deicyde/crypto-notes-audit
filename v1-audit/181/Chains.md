# Note 181 · Can the tests on all components miss the wrong answer?

**Yes, before the filter is applied.** There are three-vertex shifts with identical periodic points, identical reachability between components and a signed lag-one equivalence that passes every individual component test. There is no surjective block code from the first to the second. Unlike [finding 84](README.md), this is a negative instance of conjugacy itself.

Adding one arrow makes the shifts conjugate. Now the same local answers are correct and the filter passes. The shortest nonnegative equivalence and the shortest chain of elementary steps can still be arbitrarily long. The [actual algorithm][search] checks the filter and makes no inference about coding radius from the signed lag. [Theorem 1.1][paper] survives both tests.

## The two verdicts

Write $U(a,b,d)$ for the upper unitriangular matrix with entries $a,b,d$ in positions 12, 23, 13. Compare $A=U(1,b,1)$ with $B=U(1,b,1+k)$, $k>0$. Put

$$
R=U(0,k,0),\qquad S=U(1,b-k,1).
$$

Then $RS=A$ and $SR=B$. Only the three loops give periodic points. Both matrices have transitive support. In [the formal test][test], reciprocal nonzero entries of $R,S$ occur only on the diagonal. Every piece has one vertex, and all three restricted matrices are $[1]$. The negative sign test fails to find a negative sign and the mixing test requires two paths, so there is no obstruction in that predicate.

* At $b=0$, the product $RS$ has zero in position 23 even though $R_{23}S_{33}=k$. The [filter][filter] rejects it. No power delay repairs this, since $(A^jR)_{23}=k$ and $(B^jS)_{23}=-k$ forever. In the [paper's test][sign], vertex 2 reaches only itself and its row line is not preserved. Independently, all paths extend in both directions, so the source has $3+2n$ distinct words of length $n$, the target $3+(2+k)n$. An onto code of radius $r$ would require $kn\le4r$ for every $n$. Thus even surjectivity is impossible.
* At $b=1$, both products have every upper triangular entry positive. There are no forbidden paths in either product. The first nonnegative $B^jS$ occurs at $j=k-1$. In fact every conjugacy needs forward radius at least $\lceil k/2\rceil$, and $k$ elementary steps suffice and are necessary. This is exponential in the bit length of $k$. Lean's [input size][size] includes the entries themselves.

## Exact independent test on the whole three-vertex chain

Take $A=U(a,b,d)$ and $B=U(a,b,d+k)$ with $a,b,k>0$ and $d\ge0$. Conjugacy holds exactly when $\gcd(a,b)$ divides $k$. If so, take the least nonnegative $x$ with $a\mid k+bx$ and put

$$
y=(k+bx)/a,\qquad L=\lceil y/b\rceil.
$$

The minimum [nonnegative lag][lag] and the shortest elementary chain length both equal $L$, with one exception. For $L=1$ they equal two if **no** integers $0\le i\le a$, $0\le j\le b$ satisfy

$$
aj-bi=k,\qquad d\ge i(b-j).
$$

The minimum forward [coding radius][radius] is always $\lceil L/2\rceil$, attainable simultaneously in both directions.

**Lag lower bound.** From $RS=A^m$ both factors are unimodular. The intertwining equation makes $R$ preserve the kernels of the first two powers of $A-I$ on columns, since the same flag occurs for $B$. Thus $R$ is upper triangular, and nonnegativity forces diagonal ones. Write $R=U(i,j,z)$. Intertwining gives $aj-bi=k$. The 23 entry of $S$ gives $j\le mb$, while $i\ge x$ forces $j\ge y$. At lag one the 13 entry of $S$ is $d-z-i(b-j)$, giving the extra condition. Multiplying the forward factors of a chain in order and the backward factors in reverse gives a shift equivalence of lag the number of steps, even with intermediate sizes unrestricted.

**Construction.** At current corner $d$, an elementary step with factors $U(i,j,0)$ and $U(a-i,b-j,d-i(b-j))$ changes the corner by $aj-bi$. This proves sufficiency in the lag-one test. For $L\ge2$ use $(0,b)$ for the first $L-1$ steps, then $(x,y-(L-1)b)$. The corner has gained at least $ab$ and $x<a$. In the exceptional case use $(0,y)$ then $(x,0)$, permissible since $ay=k+bx$. Each [regrouping][step] uses the current and next symbols forward, and previous and current backward. Center the composite by a shift through half its length rounded down. This gives the asserted upper bound on both radii.

**Radius lower bound.** A conjugacy fixes the three constant paths in order because it preserves which pairs occur as the left and right tails of one path. The $a$ orbits going from vertex 1 to 2 are permuted, with their single transitions moved in time by integers $\alpha_i$. Likewise the $b$ transitions from 2 to 3 move by $\beta_j$. All displacements have absolute value at most the forward radius $r$, since a constant window produces a loop.

From 1 to 3 there are $d$ direct orbits and one orbit for each pair $i,j$ and transition separation $n\ge1$. For $n\ge N=2r+1$ no window sees both transitions. The image has the permuted labels and separation $n+\beta_j-\alpha_i$. Count the finitely many remaining orbits on both sides. This gives

$$
d+ab(N-1)=d+k+\sum_{i,j}(N-1+\beta_j-\alpha_i).
$$

Thus $k=a(br-\sum_j\beta_j)-b(ar-\sum_i\alpha_i)$. Both parentheses are nonnegative integers, so the divisibility condition is necessary and $y\le br-\sum_j\beta_j\le2br$. This proves the sharp lower bound directly from the symbols.

For $a=2,b=3,d=0$, increasing the corner by one requires **two** steps because the only candidate $(1,2)$ costs one unavailable direct edge. Increasing it by eleven requires **three** steps and radius **two**. Counting words alone would allow radius one in the latter case.

## Checks

[Chains.lean](Chains.lean) checks the factor identities, displacement identity and the two numerical lower bounds under their arithmetic hypotheses. [shifts.py](shifts.py) compares the formulas with finite searches over feasible factors and displacement sums on 4,320 examples, and checks 100 forks. It does not enumerate conjugacies. The arguments from arbitrary matrices and arbitrary codes are written proofs. We did not rebuild the upstream project. Use Python 3 and Lean 4.34.1 with Mathlib on LEAN_PATH.

~~~sh
python3 -B shifts.py | diff -u shifts.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false Chains.lean | diff -u Chains.log -
~~~

[search]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Algorithm.lean#L32-L53
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/tex/intro.tex#L7-L17
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/SmallConjugacies/Obstructed.lean#L12-L26
[filter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Signs/Definitions.lean#L11-L20
[sign]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/tex/algorithm.tex#L9-L16
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Algorithm.lean#L22-L23
[lag]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Definitions.lean#L62-L78
[radius]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Definitions.lean#L21-L30
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Williams/Step.lean#L3-L38
