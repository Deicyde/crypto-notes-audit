# Note 192 · Can a solution cross an equation boundary?

**Verdict on [#54](https://github.com/Deicyde/crypto-notes-audit/blob/5e4a4ba9b61e11dff274c90bf03e4de5854ed36e/FINDINGS.md#L68).** I found no failure of either main theorem. The original construction uses extremely large variable numbers. The more serious risk is that joining many equations into one could admit extra solutions. I found a false solution for $x^{64}-2$ **only after deleting eight length constraints**. Both the paper and Lean include those constraints.

## The actual claims

[Theorem 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/tex/intro.tex#L17-L23) requires the exact set of length tuples, including zero lengths. [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Statements.lean#L33-L42) fixes one computable function per numbered alphabet with at least two letters, uniform in the arity and polynomial terms. It requires the first $d$ variables to occur and tests both directions for every natural tuple. Even the zero polynomial, with no terms, retains the designated variables through the [common prefix](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Gadgets.lean#L129-L141). For $d=0$ there is one empty tuple, which passes exactly for the zero constant.

The [omitted algorithm for the intermediate Proposition 5.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/README.md#L43-L47) does not leave the headline reduction conditional. [Main](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L19-L24) fixes one [multiplication gadget](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Translation.lean#L170-L181) and invokes the separate [computability proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Reduction/Computable.lean#L54-L76) and [exact projection proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Reduction.lean#L71-L91). The [large identifier](https://github.com/Deicyde/crypto-notes-audit/blob/5e4a4ba9b61e11dff274c90bf03e4de5854ed36e/note-192/Names.md#L1-L5) affects literal evaluation. The [dense renaming check](https://github.com/Deicyde/crypto-notes-audit/blob/5e4a4ba9b61e11dff274c90bf03e4de5854ed36e/audit-dec27/dense192/README.md#L11-L25) preserves the designated words. Neither theorem has a resource limit.

## What breaks if the length checks are dropped

Use the direct expansion of [the square and product construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Arithmetic.lean#L57-L89). The following test concerns that construction. The existence theorem allows other multiplication gadgets.

To impose $U\mid V$, [the two consecutive equations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Translation.lean#L91-L95) are

$$
aXZ_1=Z_1aY,\qquad Z_2bY=bXZ_2,
$$

with $a\ne b$ and [only three prescribed lengths](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Translation.lean#L129-L143) $|X|=U-1$ and $|Z_1|=|Z_2|=V$. What if one checks the concatenated words alone?

For **every** $u\ge3$, set $v=u^2-2$. For each $j=0,1,2,3$, take $U=u+j$ and $V=v+ju=uU-2$. None of the four divisibilities holds. The following words meet all three prescribed lengths.

$$
X=a^{U-2}b,\quad Y=\varepsilon,\quad
Z_1=(aX)^{u-1}a^{U-2},\quad Z_2=b^V.
$$

Both concatenated sides reduce to $(aX)^u a^{U-2}b^{V+1}$. The first equation's left side is $U-1$ letters longer than its right side. The second is shorter by exactly that amount. For example $u=3,j=0$ gives $U=3,V=7$, $X=ab$, $Y=\varepsilon$, $Z_1=aabaaba$ and $Z_2=b^7$. The two sides split at positions 10 and 8.

This matters at the [actual threshold $K=2\cdot10^{13}$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Squares.lean#L102-L119). For $u\ge K$, $v=u^2-2$ still satisfies [the required upper-bound condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Squares.lean#L80-L85). Dropping both alignment rows for each of the four pairs therefore lets this incorrect square through. The pairs use [separate word variables](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Gadgets.lean#L75-L104) and each pair still has equal total lengths, so all neighboring equations can keep their genuine witnesses.

For $t\ge0$, the ordinary square is imposed by

$$
2s=(K+2t)^2-2(K+t)^2+K^2.
$$

Lower just the middle large square by two. This raises $s$ by two. In the product equation $2w=(x+y)^2-x^2-y^2$, use $x=y=1$ and change only one ordinary square. The [suffix recursion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Reduction.lean#L37-L68) starts at one, so the first 63 products for input $x=1$ can all be correct. At the 64th product the two tests give

| Polynomial | Square raised by two | Final product | Consequence if the eight rows are omitted |
|---|---|---:|---|
| $x^{64}$ | $x^2$ | 0 | Adds the wrong designated length 1 |
| $x^{64}-2$ | $(x+y)^2$ | 2 | Makes an unsolvable instance solvable |

For the second row no natural number has 64th power two. The two tests distinguish preservation of a projection from preservation of mere solvability.

## Why the actual proof blocks both examples

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/tex/equations.tex#L32-L39) requires equal substituted lengths **for each component**. [Lean generates every row](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Gadgets.lean#L129-L136) using [the lengths of the substituted words](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Background/Substitution.lean#L46-L53). [Splitting the concatenation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Background/Substitution.lean#L90-L100) then recovers every component equation, even for empty words. In one affected pair, restoring either row forces the proper split and [hence divisibility](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Translation.lean#L19-L40), excluding these values. [Padding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Background/Substitution.lean#L110-L137) preserves the entire constraint list.

[Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/tex/intro.tex#L9-L13) also survives the dependency check. [The enumerable-set theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/Diophantine.lean#L10-L18) and [its polynomial formulation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/Diophantine/Formulas.lean#L57-L67) give the first-coordinate representation. [Main](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L31-L73) obtains one fixed strictly regular instance representing a halting set. Appending $|X_0|=n$ preserves strict regularity because $X_0$ already occurs. Thus every query satisfies [the decision procedure's promise](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Partrec.lean#L16-L22). No giant name has to be generated anew from $n$.

## Reproduction and limits

Run `lean Align.lean` with Lean 4.34.1 and `python3 check.py /path/to/crypto-notes` with a local Git checkout containing the pinned commit. The [standalone Lean proof](Align.lean) checks the word identities, failed divisions and restoration of either length row for arbitrary sizes. See the [axiom output](Align.log).

The [Python replay](check.py) reads the pinned pair and threshold. It checks compressed words and all 64 products in each case, including 576 large squares and 2,304 divisibility pairs. For the 5,184 triples it verifies the [nested inequalities](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/ThreeBorders.lean#L181-L183) after iterating the subtraction step and uses the [upstream implication to admissibility](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/ThreeBorders.lean#L225-L233). [Results](check.log) use exact integers. This is a source-level reconstruction with small independent checks. It neither materializes the enormous numbered output nor rebuilds the upstream Lean development.
