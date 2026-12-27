# Note 196 · Can a walk with zero signed error still miss half the group?

**Yes, even when its possible steps generate the entire symmetric group.** In the example below the two-step walk is exactly uniform on the even permutations. Every odd permutation still has probability zero. A missing target takes three forward steps even though its inverse is available in one. This happens at arbitrarily large sizes that meet the mixing hypothesis.

**Both numbered theorems survive.** [Theorem 1.4][whole] preserves the bias between even and odd permutations. [Theorem 1.1][diameter] promises a word of *at most* a given length using the supplied letters. It allows the length to depend on the target. The Lean statements for [words][statements] and [products of measures][signed] keep both distinctions. The proof actually budgets for the extra letter. This test is independent of the [overview wording in finding 64](../../model-examples/Walk.md) and the [earlier estimate of the constant](../../v1-audit/196/README.md).

## What the extra letter does

For a law on permutations, write z for its mean sign. The [pointwise error][defs] is the maximum over g of

$$
\left|n!\Pr[g]-1-z\,\mathrm{sgn}(g)\right|.
$$

When this is less than one, the support contains every element of at least one parity. If the required target g is missing, [near_support][near] supplies a generator s with $s^{-1}g$ in the support, provided the support and target are in the generated group. The [word proof][words] prefixes **s** to the word for $s^{-1}g$. The inverse in the calculation incurs no inverse letter in the word.

For a first check take every even permutation and a single four-cycle s as the generators. A walk uniform on the even permutations [stays there forever][powers], with [zero signed error][even]. Every target takes at most two letters, since any odd g equals $s(s^{-1}g)$ with the second factor even. The inverse of s really takes two. The walk ignores an available generator in this example. Can the same problem arise when every generator is sampled?

## A generating walk that becomes exactly uniform on one parity in two steps

Number points from zero, take $n\ge5$ and put $N=n!/2$. On the N odd permutations give g integer weight

$$
w(g)=1+f(g),\qquad f(g)=[g(2)=0]-[g(2)=1].
$$

All even permutations have weight zero. Divide by N to get probabilities. The generator set consists of **exactly** the positive-weight permutations. These weights sum to N because left multiplication by the even permutation $\tau=(0\ 1)(3\ 4)$ negates f. Right multiplication by $\tau$ leaves f unchanged.

For an even target h the two-letter weight is

$$
\sum_{g\ \mathrm{odd}}(1+f(g))(1+f(g^{-1}h))=N.
$$

The first linear term sums to zero by left multiplication. Pairing g with $g\tau$ negates the second linear term and the product term. Odd targets have no such words. From now on every step swaps the occupied parity and preserves uniformity there. Thus for every $r\ge2$ the signed error is exactly zero, the ordinary scaled error is one, and exactly half the group is missing. This works for either parity of r, however large the length lower bound in Theorem 1.4.

Take $q=(0\ 2\ 1\ 3)$. It sends 2 to 1, so it is absent. Its inverse sends 2 to 0 and receives weight two. A two-letter word is even, and every odd target occurs at length three. Consequently q costs exactly three positive letters. This also proves generation and gives the exact directed diameter. Two steps plus the one additional generator really can be necessary for this support argument. It does not imply that the asymptotic diameter bound is tight.

## Where the mixing hypothesis holds

The [paper][score] and [Lean][defs] sum squared image probabilities over all ordered distinct t-tuples and require this score to be at most two. Write $M=(n)_t$ for the number of tuples. If $t\le n-2$, every image of a fixed tuple has equally many odd completions. Swapping two unused points pairs the even and odd completions. The largest weighted image probability is therefore at most $2/M$. Each of the M rows has sum one, so the score is at most two.

This includes $t=n-2$ for every sufficiently large n because $(n-2)\log(n-2)$ eventually exceeds $10^6\log^2 n$. Theorem 1.4 does not require $3t\le n$. Even if that extra limit from the doubling theorem is imposed, [the source supplies eligible smaller t][threshold]. Repeat the same law enough times to meet any specified lower bound on the number of factors.

The exact one-step scores are

| Number of points t | Score |
|---|---:|
| $0\le t\le n-3$ | $1+2t/(n(n-1))$ |
| $n-2$ | $1+2/n$ |
| $n-1$ or n | $2+4/n$ |

For the first row, fix an input tuple and average over its uniformly chosen image. The image probability is $(1+d)/M$ where d is the conditional mean of f under a uniform odd permutation. Its mean is zero. The score minus one is the mean of $d^2$ over both tuples. With probability $t/n$ the input contains 2, and the mean square is $2/n$. Otherwise the image of 2 is uniform on the unused points, since at least two further points remain free. The square is $1/(n-t)^2$ precisely when the unused set separates 0 from 1, an event of probability $2t(n-t)/(n(n-1))$. Combining the two cases gives the first row.

At $t=n-2$ each image determines just one odd permutation and $M=N$. The mean of $w^2$ over the odds is $1+2/n$. At $t=n-1$ or n the permutation is determined without knowing its parity, and $M=2N$. This doubles the score. In fact at either endpoint **any law confined to one parity mixes exactly when uniform on that entire parity**. For counts $c_i$ on all N slots, including zeros, set $T=\sum c_i>0$ and $Q=\sum c_i^2$. The score is $2NQ/T^2$, and

$$
\sum_i(Nc_i-T)^2=N(NQ-T^2).
$$

This argument also works for real weights. After the second step every score up to $n-2$ is one and both endpoints are two. Even testing every point permits a uniform parity class to miss the other half.

## A separate check using equal weights

For $n\ge4$ omit just one odd permutation q, the inverse of a four-cycle s, and sample all remaining odd permutations uniformly. Again q takes three positive letters. Each nonidentity even g is $s(s^{-1}g)$ with both letters available. Applying this factorization to $s^{-1}q$ gives q in three letters.

Put $b=N-1$ and let $U_r$ be the uniform law on the parity of r. At length r the law is

$$
U_r+(-1/b)^r(\delta_{q^r}-U_r).
$$

At one step this subtracts the omitted point. Convolving a uniform parity class with any law on a single parity gives the corresponding uniform class, so multiplication proves the formula inductively. The maximum signed error is $2/b^{r-1}$. For $t\le n-2$ each starting tuple sees one distinguished image under $q^r$ and a uniform background. Squaring gives $1+(M-1)/b^{2r}$ for the collision score. Since $M\le N$, this is at most two. The equal-weight family approaches signed uniformity, while the weighted family attains it exactly.

## Evidence and reproduction

* [Direction.lean](Direction.lean) imports the upstream definitions and sign lemma. It checks the even-walk support, the two-letter example and the use of the extra generator. Its combined theorem takes the threshold, mixing and signed uniformity as hypotheses.
* [Odd.lean](Odd.lean) checks the equal-weight example’s generating set and exact positive word length for every $n\ge4$ using the original word predicate.
* [Exact.lean](Exact.lean) uses Std with mutually inverse maps, a duplicate-free list of all odd permutations and the stated parity rules as inputs. It checks the cancellations, normalization and integer word counts at every length from two onward. For actual permutations the sign homomorphism supplies those rules, a transposition pairs the two classes of size N, and dividing the counts by $N^r$ gives the [independent product law][law].
* [Endpoint.lean](Endpoint.lean) proves the variance identity and exact endpoint criterion for integer counts. The links to tuples and real probabilities, the intermediate scores and the equal-weight probability formula are written arguments. We did not recompile the full diameter proof.

With absolute paths to both checkouts, use the pinned Lean 4.34.1 project.

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build GroupDiameter.Sign Shared.Probability.Uniform
lake env sh "$AUDIT/audit-dec27/sign196/replay.sh" "$SOURCE"
~~~

The [runner](replay.sh) compares the combined [21 axiom reports](expected.log) from the four separate compilations. It checks the [four-point example](direction.py) against [its log](four-points.log), the [equal-weight walk](omitted.py) against [degrees 4–6](omitted.log), and the [weighted walk](weighted.py) against [degrees 5–6](weighted.log). Those finite tests lie below the growth threshold. The general argument above is what places the examples inside the theorem.

[whole]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L54-L63
[diameter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L9-L17
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Statements.lean#L18-L31
[score]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L23-L31
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Definitions.lean#L45-L73
[near]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Sign.lean#L47-L59
[words]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L49-L60
[powers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Subgroups.lean#L15-L22
[even]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Sanity.lean#L115-L136
[threshold]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Sanity.lean#L43-L53
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Definitions.lean#L21-L37
[signed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Statements.lean#L91-L95
