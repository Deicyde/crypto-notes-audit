# Note 164 — the two quantifiers on the field basis

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/tex/intro.tex#L19-L26) proves a lower bound in any basis and says the function is in P in a polynomial basis. The [formal lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Statements.lean#L18-L25) is universal in the basis at each length. The [P theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Statements.lean#L42-L51) provides one suitable sequence of polynomial bases. **This distinction is necessary.** Even among polynomial bases, choosing one independently at every length can give an undecidable language.

## Exact criterion

For each $N\ge2$ write the [chosen power basis](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Definitions.lean#L69-L81) as $1,\theta,\ldots,\theta^{N-1}$. Its defining polynomial is

$$
f_N(X)=X^N+\sum_{i=0}^{N-1} a_i X^i .
$$

It has degree $N$ by linear independence, and $a_0=1$ by irreducibility. The resulting product-bit language belongs to P **if and only if** the coefficients of these particular polynomials are obtainable in polynomial time from unary $N$. The [plain-string version](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Language.lean#L58-L86) ignores the trailing zero to four extra bits at lengths at least five, so it gives the same criterion. Finitely many small lengths are immaterial.

The forward computation from the coefficients is [polynomial multiplication and reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/InP.lean#L17-L42). For the converse let $b_j$ be the first coordinate of $\theta^{N+j}$ for $0\le j<N$. Each is one evaluation of the Boolean function on a string of length $5N$. Split $N+j$ into at most three exponents between zero and $N-1$, using $2N-1\le3(N-1)$, and fill any remaining factors with the coordinate vector for 1. The defining relation gives $b_0=1$ and

$$
 b_j=a_{N-j}+\sum_{h=1}^{j-1}a_{N-h} b_{j-h},\qquad 1\le j<N .
$$

Indeed the powers with exponents between 1 and $N-1$ have zero first coordinate. The recurrence determines the coefficients successively from $N$ evaluations and polynomial extra work.

## One fixed input per odd degree already separates the choices

For every odd $N\ge3$, both $\theta$ and $\theta+1$ give power bases. Substituting $X+1$ in $f_N$ toggles the coefficient of $X^{N-1}$, since $N$ is odd. The same input string for either choice, with unit vectors at indices $(N-1,2,0,0,0)$ in the five blocks, has answer $b_1=a_{N-1}$. Thus the two answers are opposite. For any undecidable set of natural numbers choose the basis at $N=2j+3$ making this bit equal to membership of $j$. A decider for the resulting language would decide that set.

The [upstream construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/InP.lean#L37-L42) avoids this problem by finding the coefficient list uniformly. Its nonconstructive choice of a root does no harm because every root of that polynomial gives the same coordinate calculation. The [all-length hardness proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Language.lean#L88-L125) works for any sequence and uses the uniform sequence to get one language in P. Thus the stronger universal interpretation fails, while the actual theorems agree.

This is a written proof. Run `python3 -B bases.py` to reproduce the [check](bases.py) and [log](bases.log). The script enumerates every monic irreducible binary polynomial of degrees 2 through 10, forms the Boolean answers on the stated inputs, checks the recurrence and checks all odd-degree translated pairs in that range.
