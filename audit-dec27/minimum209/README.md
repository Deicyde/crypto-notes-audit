# Note 209 · The last length at which degree one suffices

**No discrepancy in Corollary 1.3.** The [paper][paper] and [formal statement][statement] minimize over all Boolean functions that depend on every input bit. The error allowance is exactly $1/3$ at each input. Both permit finitely many polynomials drawn with [arbitrary probabilities][law]. The [exported proof][main] combines a universal lower bound with an existential upper bound for all sufficiently large lengths.

Those choices matter even for the **minimum**, where switching to an easier function could conceivably hide a difference. We get the following exact finite test of the two definitions.

* For positive $n$ the minimum over the reals is one precisely for $1\le n\le5$.
* At five bits there are exactly 32 qualifying functions. All are majority with some inputs flipped. Each has a unique successful probability law on affine polynomials. It gives six polynomials probability $1/6$ each.
* With a bounded number of independent fair bits to choose the polynomial, the minimum at five bits is **two**. This restriction is absent from [Definition 1.1][definition] and its [formal version][lean]. Neither the restriction nor strict error below $1/3$ is implicit in the word “constant”.

The proof combines a finite classification, a sharp inequality for majority and a restriction argument for all larger lengths. The classification works over **every characteristic-zero field**. The formal checks on the original probability law are over the reals.

## Why the minimization cannot escape the five-bit example

Identify a function on $n$ bits with its truth table. Bit $x$ of the integer encoding gives the answer at the assignment whose set coordinates are the one bits of $x$. Call a table passing if a random affine polynomial is right with probability at least $2/3$ on each assignment. Restriction preserves this property by substituting constants. So do input flips, permutations, and output complementation, by replacing $p$ with $1-p$.

All two-bit tables pass. Choose one of the four inputs uniformly to omit, and interpolate on the three others. Starting there, [the checker](check.py) tries every ordered pair of passing opposite faces, then tests every other face. A function ignoring an input passes whenever its restriction does, by ignoring that input in the law as well.

| Bits | Pairs tried | All faces pass | Also depend on all bits | Of those, passing |
|---:|---:|---:|---:|---:|
| 3 | 256 | 256 | 218 | 122 |
| 4 | 25,600 | 7,568 | 7,010 | 144 |
| 5 | 492,804 | 2,084 | 32 | 32 |
| 6 | 4,343,056 | 4,956 | 0 | 0 |

For three and four bits, the remaining essential functions fall into 10 and 35 classes under the symmetries above. The [certificates](certificates.json) have one entry for each class. They contain integer weights on inputs, an upper bound on the weighted number of correct answers, and, for each passing class, a matching law. A law entry lists the multiplicity, constant term and slopes in increasing coordinate order.

To check the upper bound, write the interpolation rows as $(1,x)$. For any affine polynomial, take an independent basis of the rows it gets right. Extend that basis to full rank with arbitrary input rows and interpolate the target values on the enlarged set. Every old correct answer remains correct by linearity. Thus it suffices to inspect the 58 or 3,008 invertible row sets respectively. Integer determinants and adjugates give exact tests over every characteristic-zero field. Since weights are nonnegative, averaging the bound rules out a law when the ratio is below $2/3$. All 36 rejected classes have such a certificate. The accepted classes have direct lower witnesses. For example, the four-bit table `0x17f` attains $11/16$ using 16 equally likely draws.

At five bits the 32 essential candidates are exactly the orbit of $f(x)=[|x|\le2]$. We verify the law below. At six bits there is no essential candidate.

**Why this stops the search.** Any function depending on all $n\ge2$ inputs has a face depending on all $n-1$ remaining inputs. Choose a face $x_i=b$ maximizing the number of essential coordinates. If it ignores $j$, the opposite face must depend on $j$. At some setting of the other bits, one value of $j$ therefore makes the two faces disagree. Fix $j$ to that value. The new face depends on $i$ and keeps every earlier essential coordinate, since the old face ignored $j$. This contradicts maximality. Iterating reaches six bits. Finally, for any nonconstant function the two different target values cannot both have probability at least $2/3$ under a law on constants. The identity handles one bit.

## A sharp inequality and the equality case

For $f(x)=[|x|\le2]$, consider the 30 inputs of weights one through four. Pair each one of weight one or two with its complement. Label these 15 pairs by the edges of the complete graph on $1,\ldots,5,*$. An edge $ij$ describes the lower-weight input with ones at its endpoints, omitting $*$.

For $p(x)=c+\sum_i a_i x_i$ put

$$
t=(c-1)/2,\quad z_*=t,\quad z_i=a_i+t,\quad D=2c+\sum_i a_i-1.
$$

On edge $ij$ the two errors, as differences from the desired outputs, are $z_i+z_j$ and $D-(z_i+z_j)$. If $D\ne0$ at most 15 tests succeed. If $D=0$, the six entries of $z$ cannot all vanish since $D=1+\sum_v z_v-2z_*$. With $k$ nonzero entries there are at most

$$
\binom{6-k}{2}+\lfloor k^2/4\rfloor
$$

zero-sum edges. Among the nonzero entries, split each pair of possible opposite values across two sides. All zero sums cross between the two sides. This works without an ordering of the field. For $k\ge2$ the bound is at most nine. For $k=1$ exactly ten edges succeed twice.

So an affine polynomial is correct at most **20 times out of 30**. Every draw with positive mass in a passing law must attain equality. Solving $D=0$ with a single nonzero entry gives precisely

$$
1-x_1,\ldots,1-x_5,\quad 3-\sum_i x_i.
$$

On either input of an edge exactly the two corresponding polynomials fail. Thus each pair of masses sums to at most $1/3$. Summing the five inequalities incident to one vertex of mass $u$ gives $1+4u\le5/3$. Every mass is at most $1/6$, forcing uniformity. The all-zero and all-one assignments each miss only the last polynomial. This proves existence and uniqueness. The linear change of variables for each input flip transports both conclusions to the entire orbit.

## Exactly what changes with bounded randomness

For $B\ge1$ equally probable draws, including repetitions, the optimal worst number of errors for this five-bit threshold at degree one is

$$
\lceil B/3\rceil + [B\equiv3\pmod6].
$$

The average bound gives the ceiling. When $3$ divides $B$, equality requires all six multiplicities equal. Conversely, write $B=6r+s$ and use $r$ copies of the optimal list. For $s=2$ add the two constant polynomials, exactly one of which fails at every input. Otherwise add $s$ distinct members of the list. Each edge misses at most two extras.

A bounded fair-bit sampler can be padded to $B=2^m$, so it cannot reach the degree-one threshold. An unbounded sampler can draw three bits repeatedly until one of six designated strings appears. To see that **degree two suffices with a bound**, the last check in [check.py](check.py) specifies 16 equiprobable quadratics by permutations and flips of three formulas and evaluates each on all 32 inputs. At most five miss on any one input.

The [asymptotic conclusion][asymptotic] would survive even this change. Restricting the laws preserves the lower bound. In the upper bound one can feed the [address construction][address] the explicit polynomial for OR of the clash tests, instead of taking an optimizer. The [scale sampler][sample] at $k=1$ uses only probabilities $2^{-2-j}$. [Taking $t=2$][or] gives error at most $1/4$ at degree $8s$. The subsequent substitutions, multiplication by the lookup sum and input renaming are deterministic. Thus the same $49r+1$ upper bound works with a finite fair tape at every length used by that construction. See also the [independent analysis of the asymptotics](../../v1-audit/209/Corollary.md).

## Replay and limits

With Lean 4.34.1, Python 3.10 or later, and absolute checkout paths, run

~~~sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build OrDegree.Statements Shared.Probability.Expectation Shared.Algebra.MvPolynomial.Basic
lake env sh "$AUDIT/audit-dec27/minimum209/replay.sh" "$SOURCE" > fresh.log
diff -u "$AUDIT/audit-dec27/minimum209/verified.log" fresh.log
~~~

[Pair.lean](Pair.lean) counts ordered edges, doubling the bound of 20 to 40. [Cube.lean](Cube.lean) connects that count to evaluation of the original multivariate polynomials, proves dependence on all five inputs, the error lower bound, the necessary form of each positive-mass draw in the transformed coordinates, the six equal masses and their incompatibility with a power-of-two denominator. The [runner](replay.sh) recompiles both files with warnings fatal, compares [14 axiom reports](expected.log) and repeats the [exact integer checks](check.log). The replay uses compiled dependencies.

The enumeration and explicit upper witnesses are Python checks. The interpolation reduction, general face argument, extension to other fields, arbitrary $B$ formula and the asymptotic comparison are written arguments. The finite program checks the uniform construction through $B=1000$. The Lean checks do not reprove the asymptotic result or verify the Python program.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L34-L38
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L9-L17
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Definitions.lean#L26-L42
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Statements.lean#L55-L60
[asymptotic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction.lean#L62-L87
[address]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/Addressing.lean#L61-L94
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Construction.lean#L48-L56
[or]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Construction.lean#L117-L123
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Main.lean#L47-L48
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Definitions.lean#L3-L20
