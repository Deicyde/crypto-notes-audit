# Note 192 · Can the polynomial input hide a decision problem?

**No.** There is a direct route from [Theorem 1.2][interface] to [Theorem 1.1][paper] that changes only the polynomial's coefficients. It works with fixed arity, fixed exponent vectors and fixed coefficient signs. It uses the output equation and constraints exactly as returned, even if the reduction guarantees only ordinary regularity.

## What a caller has to compute

Lean takes the arity $d$ separately. The [finite set of terms][terms] has one pair $(c,e)$ per nonzero coefficient, where $e$ is the full length-$d$ list of exponents. Given an expression, expand sums and products using integer addition and convolution, collect equal exponent vectors by **adding** coefficients, and discard zeros. All these operations terminate on finite data. Each vector recovers its exponent function by indexing, so this gives precisely the support and coefficients used by Lean. The [numbering of finite sets][coding] is effective too. The [evaluation lemma][eval] checks that reading this set back preserves the value of the polynomial.

The arity matters even for the empty set of terms. The zero polynomial admits every tuple in $\mathbb N^d$. When $d=0$, there is one tuple and a nonzero constant is encoded by a single term with empty exponent list. These cases are included in the formal claim.

## A second way to obtain undecidability

Take the [fixed polynomial][dprm] $P(T,Y)$ representing the [undecidable halting set][halt] by existential quantification over $d$ natural coordinates $Y$. On input $n$, specialize $T=n$ first. For each remaining exponent vector $e$, compute

$$
a_e(n)=\sum_k c_{k,e}n^k,\qquad P(n,Y)=\sum_e a_e(n)Y^e.
$$

Pass $d$ and the pairs $(a_e(n),e)$ with nonzero coefficient to the single computable function promised by Theorem 1.2 for the given alphabet. For every $n$ the output is regular. It is solvable exactly when some $Y$ makes $P(n,Y)=0$. Thus even a solver required to halt [only on regular instances][promise] would decide the halting set. This argument needs no algorithm for finding a representing polynomial from a program. One fixed finite polynomial suffices.

Even changes in the support can be eliminated. Group the nonzero terms of $P$ by $e$. For a group with largest exponent $m$, put $B_e=\sum_{k<m}|c_{k,e}|$. Choose the computable cutoff $N=1+\max_e B_e$, with empty maximum zero. For $n\ge N$ and $m>0$, the lower terms have absolute sum at most $B_e n^{m-1}<n^m$. The leading integer coefficient therefore determines the sign. Constant groups are already fixed. Deciding the tail would decide the entire set by hardwiring finitely many answers below $N$.

[Upstream's proof][original] instead fixes a word equation and appends a length constraint. Neither argument needs a fast implementation of the [reduction][compute].

## Check

For $1+T-2T^2$ at $T=1$, converting the three specialized terms directly to a set would lose a copy of $1$ and turn zero into $-1$. For $1+T-T^2$ it would turn $1$ into zero. These are checks on the order of operations. Lean uses the already collected coefficients.

Run `python3 -I -B specialize.py` with Python 3.10 or later. The [script](specialize.py) checks 1,313,375 evaluations for 31,375 small polynomials, including arity zero after specialization, and tests the support and sign cutoff. The [transcript](specialize.log) records a finite arithmetic check. The argument above covers arbitrary inputs.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/tex/intro.tex#L11-L23
[interface]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Statements.lean#L33-L42
[terms]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Definitions.lean#L111-L114
[coding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/PartrecTypes.lean#L60-L76
[eval]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Reduction.lean#L18-L33
[dprm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L26-L29
[halt]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L45-L52
[promise]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Partrec.lean#L16-L22
[original]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L57-L73
[compute]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Reduction/Computable.lean#L72-L76
