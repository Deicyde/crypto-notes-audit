# Note 191 · Does any modulus rule out a zero product?

**For every input to the fixed reduction in Theorem 1.1, every positive modulus admits a zero product modulo that modulus.** This includes every nonhalting input. Even so, the product we construct is a nonzero integer matrix. It uses the input matrix exactly twice, follows a single path in the graph, makes exactly three switches and has the displacement required of a successful word.

The distinction is the order of the quantifiers. Given any finite collection of moduli, one word passes all the tests by taking their least common multiple. The word can depend on that collection. The [actual theorem][main] requires one word giving an exact zero. [Proposition 5.1][prop] and [the formal reduction][reduction] retain that requirement. We found no refutation. This check isolates the step beyond the [switch count](Switches.md) and the endpoint tests that is needed on actual inputs.

## Where a false zero can arise

Use the [integer matrices chosen in Lean][fixed]. Write $R$ for the integer numerator of $vu^\top$ and $W$ for a product of integer inner letters in action order, with later letters on the left. Write $W_{\mathbb Q}$ for the corresponding product before clearing denominators. If $r$ clears the singular letter and $D$ is the product of the inner denominators, then

$$
R W R=rD\,(u^\top W_{\mathbb Q}v)R.
$$

This is the [rank-one calculation][rank] with the [actual integer multipliers][den]. We will force divisibility of the entire product without forcing its vanishing.

For any machine with at least one halting input, fix a finite sequence of rules from the start to halt, ignoring their tests. Such a sequence exists for every machine with undecidable halting set, since an empty halting set is decidable. The rules are fixed independently of the input to be tested. Put $N=2^n$. Use the following [graph edges][edges].

1. Start at $(0,N)$ after the loading edge. For each rule take the marked turn immediately, then one exit for that rule with no intervening loop. Each pair increases the horizontal coordinate by at least four and the vertical coordinate by at least one, by the [exit table][exits]. Call the final position $(B,H)$.
2. Switch up one and go down $H+1$ steps without marking. Switch right. Go unmarked to $(L,0)$, where $L\ge\max(B,7N)$ also dominates $h_j(y)=y_1+jy_2$ for every point marked so far and each $j=1,2,3,4$.
3. Switch left and return to $(7N,0)$. The final edge lands at $(0,N)$, as required by the [displacement condition][end]. It reduces the initial mark from 17 to 16. Every remaining mark is positive and divisible by 16.

Call this the baseline. The loading and final edges enter through $u,v$. Only the inner letters occur in $W$. The walk follows the graph even when it guesses an inapplicable rule. The proof must exclude just such guesses.

## Exact arithmetic for arbitrarily long sweeps

Put $P=\prod_j p_j$ and $A=P^8=\mu(1,0)$. For the baseline let $f$ be the sum of marks at each point. Define

$$
X=A^L\sum_y\frac{f(y)}{16}\mu(-y).
$$

This is a positive integer. Each prime exponent in $A^L\mu(-y)$ is $8(L-h_j(y))\ge0$. Now take $t$ extra right steps before the last switch and $t$ extra unmarked left steps after it. For extra right step $i$ choose mark $-16b_i$, with $b_i$ zero or one. The endpoint stays fixed. By the [path formula][formula], $u^\top W_{\mathbb Q}v$ is $\kappa_3\mu(0,N)$ times the weighted sum of marks. The extra right marks change that sum by $-16\sum_i b_i A^{-L-i}$.

The extra right letters have denominator one and the extra left letters have denominator exactly $A$. Indeed the unwrapped left letter is $\operatorname{diag}(1/A,1)$. The [wrappers and their inverses][wrappers] are integer matrices, so they preserve the least common denominator in both directions. The inner denominator product therefore becomes $D_0 A^t$ for baseline product $D_0$. Substitution gives the exact integer products

$$
R W R=C X_t,\qquad X_0=X,\qquad X_i=A X_{i-1}-b_i,
\qquad C=\frac{16rD_0\kappa_3\mu(0,N)}{A^L}R.
$$

The matrix $C$ is nonzero. It is integral because it equals the difference between the two integer products at $t=1$ with choices zero and one. Every $X_i$ stays positive since $A\ge2$. Thus **none of these words gives an exact zero**, without invoking the paper's proof of undecidability.

## Every residue test can still pass

Fix a positive modulus $m$. Among $A^0,\ldots,A^m$ there are two equal residues, say $A^{a+d}\equiv A^a$ with $d>0$ and $a+d\le m$. Set $k=X\bmod m$. Repeat the block of $d-1$ blank steps and one marked step $k$ times, then take $a$ blank steps. At $t=kd+a$,

$$
X_t=A^{kd+a}X-\sum_{i=0}^{k-1} A^{a+id}\equiv A^a(X-k)\equiv 0\pmod m .
$$

No inverse is needed, even at the four construction primes or at 2. The explicit word uses at most $m^2$ extra pairs. A shortest choice needs at most $m-1$ pairs. In the graph on the $m$ residues with transitions $x\mapsto Ax, Ax-1$, repeated vertices can be removed from a path to zero. Every shortened choice still gives a legal sweep with a positive integer scalar.

The [reverse implication][reverse] tests exact vanishing and obtains balance from the weighted sum using a prime selected for the path. The argument above explains why finite congruence tests alone could never certify nonmortality here. It does not preclude checking a *specified* word with a modulus larger than an upper bound on its entries.

## A nonhalting example and replay

Start with counter one equal to 1. The first instruction halts if it is zero, otherwise decrements and enters a state that increments forever. Guess the zero branch. The marked turn and exit land at $(7,1)$ and $(6,6)$. Take $L=30$. With the primes in [the script](paths.py), $A\equiv1$ and $X\equiv3$ modulo 16. The graph path uses the turn and exit, the up switch, seven downward steps, the right switch, 24 blank right steps, three marked right steps, the left switch and 19 left steps. The 60-letter product including the two copies of $R$ is zero modulo 16 and nonzero over the integers. The same script checks 255 exact products and 1,027 moduli by multiplying the wrapped integer letters. Large repeated blocks are evaluated by squaring.

[Sweeps.lean](Sweeps.lean) proves positivity, the explicit modular construction and its $m^2$ bound, the paired scalar update and the simultaneous entry calculation conditional on its starting and step identities. The connection to the pinned graph and matrices, the baseline identity and the shortening argument are written proofs. This replay used cached Mathlib dependencies and did not rebuild Note 191. Compare the [Lean](Sweeps.log) and [Python](paths.log) transcripts. With SOURCE and AUDIT set to the pinned source and audit checkout paths, run

    p="$AUDIT/v1-audit/191"
    python3 -I -B "$p/paths.py" | diff -u "$p/paths.log" -
    cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
    lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true "$p/Sweeps.lean" | diff -u "$p/Sweeps.log" -

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/intro.tex#L7-L11
[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L5-L18
[reduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Reduction.lean#L31-L38
[fixed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo.lean#L54-L75
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L213-L218
[den]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Denominators.lean#L15-L27
[edges]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Graph.lean#L101-L132
[exits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Graph.lean#L55-L72
[end]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Walk.lean#L48-L53
[formula]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L99-L126
[wrappers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Matrices.lean#L49-L61
[reverse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Order.lean#L210-L223
