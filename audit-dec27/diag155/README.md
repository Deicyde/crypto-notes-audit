# Note 155 · Exact rank loss when the permanent is replaced by a yes answer

**All $2^{h^2}$ products of minors remain independent on pairs of independently chosen matched halves, for every $h≥2$.** This answers the [question left open after the tests at orders two and three](../../v1-audit/155/Diagonals.md#permanent-over-the-rationals). Over the rationals, passing from the permanent to its nonzero indicator loses exactly $2^{h^2}-1$ dimensions of the particular space used in the proof. Only the constants survive, even if the indicator construction is allowed products of every length.

**No main theorem fails.** [Theorem 7.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/determinant.tex#L3-L9) and its [formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L126-L131) require equality with the determinant or permanent on every binary matrix. [Theorem 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/intro.tex#L17-L21) concerns determinant polynomials. [The formal deduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Determinant.lean#L144-L163) evaluates the polynomial exactly. The [minimum in finding 67](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L135-L139) asks only which path sums are nonzero. A [decision tree](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Constructions/EveryFunction.lean#L9-L22) can give one accepting path for each yes input, so the indicator is a legitimate choice of output for that task. These distinctions persist even with finite inputs and attained minima.

## What the comparison measures

Write
$$
X=\begin{pmatrix}0&B\\ C^\top&0\end{pmatrix}
$$
for two independent binary matrices $B,C$ of order $h$. A matrix is matched if some permutation of its columns puts ones on the whole diagonal. For any matched pair, the two permutations together give a positive term of the permanent of $X+\operatorname{diag}y$ for every Boolean $y$. Thus every [product column](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Method.lean#L40-L45) of the nonzero indicator is identically one on these rows.

Number rows and columns from 0. For a set $S$ of cells let $I_d=\{i:(i,i+d)\in S\}$. Define
$$
 f_S(B)=\prod_{|d|<h}\operatorname{per} B[I_d,I_d+d],
 \qquad \phi_S(B,C)=f_S(B)f_S(C).
$$
An empty minor is one. These are the [paper's products](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/determinant.tex#L13-L27), with the lower half transposed for convenience. They are linear combinations of products of $2h-1$ **exact** values, by [diagonal inversion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Determinant.lean#L26-L43). The [formal argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Determinant.lean#L71-L108) proves independence on the unrestricted rows.

We prove independence already on the matched pairs. Then a linear combination of the $\phi_S$ that agrees with any linear combination of indicator columns must be constant on the matched pairs. Subtracting that constant times $\phi_\varnothing$ and using independence forces every other coefficient to be zero. Conversely, setting the entire diagonal to one gives an indicator column equal to one on every row. This proves the exact loss.

## A weight calculation

Set $t=h-1$ and let $P=\{(i,j):i+j=t\}$ be the antidiagonal. Give a variable in position $(i,j)$ the nonnegative weight
$$
 w(i,j)=(i+j-t)^2.
$$
For a minor on rows $I$ and columns $I+d$, the increasing matching has the largest total weight. The loss of a matching $i\mapsto \pi(i)+d$, with $\pi$ a permutation of $I$, is exactly
$$
 \sum_{i\in I} w(i,i+d)-\sum_{i\in I} w(i,\pi(i)+d)
 =\sum_{i\in I}(i-\pi(i))^2.
$$
It is positive for every other matching. Adding one to every weight preserves this identity because the two matchings have the same size.

In a product of the indicated minors, the increasing choices pick distinct cells on distinct ordinary diagonals. Every other choice has lower weight. On Boolean inputs, repeated occurrences of the same variable can be combined to one. This cannot increase weight. Setting variables to one also cannot increase weight. Consequently the highest term survives with coefficient one whenever the chosen increasing cells are free or have weight zero. We can read its coefficient from the values on the Boolean cube by taking successive differences. This remains valid for rational linear combinations by clearing denominators.

## First use of the weights, on B

Suppose $\sum_S a_S f_S(B) f_S(C)=0$ for every matched pair, with some nonzero coefficient. Write $S=U\cup W$ with $U$ disjoint from $P$ and $W\subseteq P$. Put ones at all positions of $P$ in $B$, leaving every other bit free. This ensures that $B$ is matched. Since the weights on $P$ are zero, the highest term of $f_S(B)$ is now exactly the monomial indexed by $U$.

Choose $U$ of largest weight among terms with a nonzero coefficient. Other sets of the same weight have different highest monomials. Extracting the coefficient indexed by $U$ gives
$$
 \sum_{W\subseteq P} a_{U\cup W} f_{U\cup W}(C)=0
 \quad\text{for every matched }C.
$$
At least one of these coefficients is nonzero. We will rule this out.

## Second use of the weights, on C

Call a diagonal active if $d$ has the same parity as $t$. These are exactly the diagonals meeting $P$, once each. Set every entry of $C$ off the active diagonals to one. Each inactive diagonal contributes the same factor to every term of the relation, because only $W$ varies. Each such factor is a positive integer since the increasing matching uses only ones. Divide it out, pointwise, before comparing the remaining products. These factors need not be constant as functions of the other entries.

**Even $h$.** Every diagonal entry of $C$ has been set to one, so every assignment to the remaining bits is matched.

**Odd $h≥3$.** Every entry between indices of opposite parity is one. A single one at any even row and even column suffices for a matching. Use that pair and match the remaining even rows with odd columns and odd rows with remaining even columns. Consider the two cells
$$
 x=(0,h-3),\qquad y=(2,h-1).
$$
Both have even indices, lie outside $P$ and belong to the active diagonal $d=h-3$.

* If either is missing from $U$, set one missing cell to one. This guarantees a matching and leaves every increasing cell of the remaining products free, since neither cell can belong to $W$.
* If both are in $U$, leave every active cell free. At assignments with no even-even one, the minor for $d=h-3$ vanishes in every remaining product. Its rows include 0 and 2, and its columns are among $h-3,h-2,h-1$. The two even rows would both need the single odd column. The relation therefore holds on these assignments too.

In all cases the relation after division holds on a whole cube. Use weights $w+1$. All the increasing cells in the active factors are free, and the highest monomial consists exactly of the active part of $U$ together with $W$. These monomials are distinct. Taking a term of maximum weight with nonzero coefficient gives a contradiction, proving independence.

The restriction $h≥2$ matters. At $h=1$ the only matched pair consists of two one-by-one matrices with entry one.

## Limits and reproduction

This measures the loss of the specified minor space. It does not upper-bound the full rank available to a different indicator argument or compare minimum program sizes. The separate [perfect matching theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L142-L146) uses [a unique permutation on its yes examples](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/graphs.tex#L89-L97) and survives. The proof here uses positivity over the rationals. Cancellation prevents simply substituting the determinant or a finite field.

Run `sh audit-dec27/diag155/replay.sh` from the audit root with Lean 4.34.1 and Python 3.10 or newer.

[Matched.lean](Matched.lean) checks the exact weight identity for arbitrary permutations, uniqueness of the maximum, coefficient extraction from Boolean evaluations with repeated variables, both matching constructions and the odd-order obstruction. [Ten axiom reports](expected.log) are compared by the [runner](replay.sh). These are standalone finite statements. The two applications to the permanent expansion, division by common factors, the rank conclusion and the comparison with the source are written proofs.

[check.py](check.py) independently enumerates all permutations of all individual ordinary-diagonal minors for $2≤h≤5$. It computes the second-stage ranks modulo two **after** removing the common factors over the rationals. Full rank modulo two proves full rational rank for these remaining integer matrices. At $h=5$, all 256 choices for the active part of $U$ give rank 32 on the 8,176 matched assignments. See the [exact output](check.log).
