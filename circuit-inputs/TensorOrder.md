# Note 145 · The order of the tensor factors matters

**Verdict.** The operator version of [Lemma 8.5](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/sums.tex#L49-L59) and the [middle move in Section 11.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/predictor.tex#L79-L96) use a standard implicit convention. Factors indexed by a subset and its complement return to their original slots. Reading the two displayed products as ordinary left-to-right concatenation breaks the error estimate, even at the parameters of the proof. The program and the Lean proof preserve the slots. This is a clarification of notation, with no counterexample to the circuit lower bound.

For a subset $J$, the factor at coordinate $i$ must be $A_i$ when $i\in J$ and $A'_i$ otherwise. One unambiguous expression is

$$
\sum_J \mu_h(J)\bigotimes_{i=0}^{N-1}
\left(\mathbf{1}_{i\in J} A_i + \mathbf{1}_{i\notin J} A'_i\right).
$$

Indeed, expand each $A_i=A'_i+(A_i-A'_i)$ **in place**. Retaining at most $h$ differences gives exactly these coefficients by inclusion–exclusion. Every omitted tensor has norm at most $\lambda^{h+1}$, so their total norm is at most $2^N\lambda^h$ for $0\le\lambda\le1$.

## An exact test

Take $N=3$, $h=2$, $A_i=U$ the averaging matrix on two points and $A'_i=W=U+(I-U)/16$. Then $\|W\|=1$, $\lambda=\|U-W\|=1/16$ and the bound is $1/32$. Subsets of sizes $0,1,2,3$ have respective weights $1,-1,1,0$ **per subset**. Putting every selected factor first yields

$$
W^{\otimes3}-3U\otimes W\otimes W+3U\otimes U\otimes W.
$$

On $\mathbf1\otimes\mathbf1\otimes(1,-1)$ this has eigenvalue $1/16$, while the target $U^{\otimes3}$ vanishes. The error already exceeds $1/32$ on this vector. [The exact checker](tensor_order.py) constructs both rational $8\times8$ matrices and checks all eight Walsh eigenvectors. The [full error norms](tensor_order.log) are $1/8$ for concatenation and $1/4096$ for the indexed formula. Run `python3 tensor_order.py`.

## The same distinction at the paper's scale

Use the [level parameters](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/exact.tex#L3-L14) and [expander](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/exact.tex#L68-L80). There are $D=2^{B-b+1}$ cells and $Q=2^{\lfloor b/6\rfloor}$ possible directions. The cell increment has a law $p$ supported on at most $Q$ cells. On functions constant inside each cell, the transition $W$ is convolution by $p$. For the character eigenvalues $\eta_\chi=\sum_u p(u)\chi(u)$, orthogonality gives

$$
\sum_\chi|\eta_\chi|^2=D\sum_u p(u)^2\ge D/Q.
$$

The trivial eigenvalue is 1. Since $D\ge2Q$, some nontrivial character satisfies $|\eta_\chi|^2\ge(D/Q-1)/(D-1)\ge1/(2Q)$.

Here $h=N/L^{12}<N$. Under concatenation every term of nonzero weight ends in $W$. The weights sum to one, since summing over $J\subseteq I$ cancels every nonempty $I$. Consequently, on a function equal to that character in the last coordinate and constant in all others, the error has magnitude $|\eta_\chi|$ relative to the input norm. For sufficiently large $L$, $b\ge L^{15}\ge32L^{12}$ and $h\ge4$, so the proposed bound would give

$$
2^N\lambda^h \le 2^{N-bh/16}\le 2^{-bh/32}
\le 2^{-b/8} < (2Q)^{-1/2}.
$$

This rules out concatenation for the intermediate **operator bound**. It does not show that the final scalar estimate fails for the particular weight functions in the note.

The [program chooses the exceptions by position](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/predictor.tex#L81-L84). Renaming records by a permutation carries their subset along. In Lean, [`few_exceptions`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Sums/FewExceptions.lean#L65-L78) uses a scalar product with the conditional choice made inside each factor. [`ex_character_pick` and `SmallBias.nearlyUniform`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Level/NearlyUniform.lean#L75-L96) keep the character and the exception bit at the same index, and [`takesSteps`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Level/ThreeMoves.lean#L62-L71) applies this to the move. These checks account for the distinction.
