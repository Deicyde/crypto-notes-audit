# Note 192 — a single equation with only pairwise length equalities

**The single-occurrence guarantee survives a stronger restriction than the formal equal-length theorem requests.** Over two letters, solvability is undecidable for a single equation with every variable occurring exactly once per side and only constraints of the form $|U|=|V|$. The variable list, its order on each side and the list of length equalities can all be fixed. Only three runs of one letter need vary with the input.

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/tex/intro.tex#L19-L28) discusses pairwise equalities for **systems** and cites other work on regularity. The [formal equal-length statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Statements.lean#L50-L62) likewise allows systems. The [formal conversion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/EqualLengths.lean#L32-L44) can repeat a variable when applying an integer coefficient. The construction below gives an independent deduction from the pinned results. No claim of priority is intended.

## A two-marker test

Let $a\ne b$ be the letters. For words $X,Y,R,S$ of lengths $A,A,B,B$, respectively, impose

$$
X\,a\,R\quad S\,b\,Y = S\,a\,Y\quad X\,b\,R.
$$

The space in the middle marks the common split after $A+B+1$ letters. Thus $XaR=SaY$ and $SbY=XbR$. If $A<B$, position $A$ of $S$ would have to be both $a$ and $b$, numbering from zero. If $B<A$, position $B$ of $X$ would have to be both letters. Hence $A=B$. In fact the test is equivalent to $X=S$ and $R=Y$. When $A=B$, choosing all four words to be $a^A$ works, including at zero.

[Split.lean](Split.lean) verifies both equivalences for arbitrary lists. Run `lean +leanprover/lean4:v4.34.1 -DautoImplicit=false Split.lean` and compare [the log](Split.log).

## Replacing all affine constraints

Start with a [strictly regular constrained equation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Definitions.lean#L43-L53) in which [every constrained variable occurs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Definitions.lean#L66-L83). For each affine constraint, move its negative terms to the other side, obtaining $A=B$ with both sides nonnegative combinations of lengths and constants.

Make two fresh patterns $X,Y$ for $A$, and two $R,S$ for $B$. In each pattern replace a constant $c$ by $a^c$. For each occurrence contributing $t|U|$, use $t$ **distinct fresh variables** with a separate pairwise length equality to $U$ for each one. Even two occurrences of the same numerical term use disjoint variables. In particular a fresh variable need not have the contents of $U$.

Append the two-marker test for each constraint to the original equation and discard the affine constraints. Each fresh pattern occurs once per side of its test. The tests are individually balanced in length, so equality of the concatenations forces equality in every test and in the original equation by splitting from the right. This is the [alignment principle](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Background/Substitution.lean#L82-L100) with no additional length constraints. Conversely, every old solution extends by giving each fresh variable an all-$a$ word of the prescribed length. The projected set of original word solutions is unchanged.

## What can remain fixed

The following version works for any undecidable attainable-length set. [Two varying runs](TwoRuns.md) suffice when we choose that set more carefully.

The [formal proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L31-L69) supplies one strictly regular instance whose possible values of $|X_0|$ form an undecidable set. Its variable $X_0$ really occurs. Compile the fixed affine constraints once. To ask whether $|X_0|=n$, append one further test with fresh variables $X,Y$ tied in length to $X_0$ and $R=S=a^n$. After collecting adjacent literals that suffix is

$$
X\,a^{2n+1}b\,Y = a^{n+1}Y\,X\,b\,a^n.
$$

Everything except the three displayed run lengths is fixed. Each $n$ gives a legal input, computably, even when $n=0$. A procedure required to halt only on this family would decide the fixed undecidable set. This is a family of varying word equations. Solvability of one completely fixed instance would be a single truth value.

The number of length classes can be large. No bound of two classes, small absolute variable count or identical variable order is used. The compiler and undecidability argument here are written proofs. The accompanying Lean check proves the two-marker test.
