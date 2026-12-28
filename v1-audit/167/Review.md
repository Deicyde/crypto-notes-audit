# Note 167 · Can the same bit length force the memory bound?

**Finding 81 leaves the main theorems intact.** At arbitrarily large encoded lengths there are genuine systems of both answers, yet a single test of the right-hand side decides every one. At other lengths we can require the opposite answers to agree simultaneously in their number of equations, unknowns, nonzero coefficients and encoded bits, and still force the full memory bound on both runs.

The [overview][overview] counts equations. The [paper][paper] counts equations plus unknowns. The [formal extraction][main] asks for size *at most* the budget, with one program fixed first. [Both grid inputs fit](../../audit-dec27/sizes167/README.md#note-167--the-pair-fits-the-same-budget). The following test concerns the stronger reading “at every sufficiently large realizable bit length.” We measure the memory of a choiceless program on the underlying structure. The [table encoding][table] supplies a size parameter only.

## A counterexample at every atom count

Fix a modulus $p>1$. For a [genuine system][linear] write $Q$ for rows, $U$ for unknowns and $J$ for nonzero coefficients. Put $s=Q+U$. The number of true entries across the tables is $D=Q+J$, since each equation has exactly one right-hand-side label, including zero. Thus

$$
D\le Q(U+1)\le M=\lfloor(s+1)^2/4\rfloor.
$$

From the [encoding calculation](../../model-quantifiers/Sizes.md#the-turing-input-is-longer), the bit length is

$$
B_p(s,D)=2s+3+2D+p[p+7+s(7+s)]+(p-1)[p+8+s^2(12+2s)].
$$

The binary table term alone increases by at least $2(s+1)^2$ on increasing $s$ by one. This exceeds $2M$. Therefore the length determines **both** $s$ and $D$.

* At $B_p(s,1)$, for every $s\ge1$, the system has one row with all coefficients zero. It is solvable exactly when its right-hand side is zero. Both answers occur. This is a fixed first-order test with linear active memory.
* At $B_2(s,M)$ for $s\ge3$, every coefficient is one and there is at least one unknown. Every row has the same left side. Solvability amounts to all right-hand sides agreeing. Both answers occur here too.

## Where the lower bound does transfer

Prescribe $Q,U,J$ with $0\le J\le QU$. For $p=2$ put $h=\min(Q,U,J,QU-J)$. For $p>2$ put $h=\min(Q,U,J)$. For sufficiently large $h$, we obtain a pair with these exact counts and identical coefficients. Every fixed program distinguishing the pair needs more than $2^{\varepsilon h^{1/3}}$ active objects in some state on **each** input, with a positive constant depending only on the program and modulus.

Take $C=32p^{18}$ and the largest $m$ with $8Cm^3\le h$. Then $h<64Cm^3$. The [grid pair][pair] has $a$ rows, $b$ unknowns, $a+b\le Cm^3$ and $e\le6a$ nonzero coefficients. Reserve the grid, one further row and one further unknown. The remaining rectangle has $(Q-a-1)(U-b-1)\ge QU/2$ entries.

**If $2J\le QU$**, add $J-e$ ones anywhere in this rectangle. Leave the other new entries and new right-hand sides zero. The new variables can all be zero. Restricting any solution recovers a grid solution.

**If $2J>QU$**, first make every nonzero [grid coefficient][signs] one. Multiply each row at vertex $v$ by $(-1)^{\sum_i v_i}$, including its right-hand side. At the two ends of any edge the original signs were opposite and the two multipliers are opposite. A single sign change of each column now suffices. These are invertible operations even for composite moduli.

Let $T$ be the sum of all unknowns. Add $T$ to each transformed grid left side, impose $T=0$ in the reserved row, and start every other new row as $T=0$. In the grid block there are now $e$ zeros if $p=2$, and none if $p>2$, since the old ones became twos. Call this count $z$. Erase exactly $QU-J-z$ ones from the remaining rectangle. The count lies between zero and $QU/2$. Set the rectangle’s variables to zero and choose the reserved variable to make $T=0$. Conversely, the reserved row forces every solution to satisfy the transformed grid. This explains why even a completely full coefficient matrix can retain the bound when $p>2$.

## Why the added relations do not give away the answer

The [grid action][laws] preserves the vertex or edge of each old atom, so the sign changes commute with the action. Fix every new atom individually. All added coefficients are independent of the twist and invariant under this action, including the all-ones cross terms. Only the old right-hand sides can change with a twist, at their original vertices. This verifies both [relation conditions][family] even for a dense matrix.

As in the [padding proof](../../model-quantifiers/Sizes.md#from-at-most-to-exactly), a fixed atom with empty cell fails the literal equivalence in `GridAtoms.translation_fixes`. The two [consequences used in the proof][atoms] still hold. Every plane avoids the empty cell and every translation fixes the atom. The [orbit and run proof][run] therefore applies with that replacement. Its constant depends on the program alone. A small run on either member would give [equal outcomes, halting times and total active counts on halting][same]. Even arbitrary time and memory cutoffs depending on the shared counts cannot separate such runs. A choice from a fixed finite menu of programs based on those counts still gives one positive exponent by taking the minimum. With an unbounded menu the [one-step construction](README.md) can instead choose a program with $O_p(\log s)$ syntax nodes and just $s+2$ active objects.

Finally, choose $Q=\min(\lceil D/2\rceil,\lfloor(s+1)/2\rfloor)$, $U=s-Q$, $J=D-Q$. Before the second term is reached, $J\le Q$ and $U\ge\lfloor s/2\rfloor$. At the second term $QU-J=M-D$. Thus for any fixed $\delta>0$ and large $s$, **every** $D\ge\delta s$ up to $M$ gives the $2^{\Omega(B^{1/9})}$ bound for $p>2$. For $p=2$ the same conclusion holds through $M-\delta s$. This leaves the thin end ranges unclassified apart from the explicit examples. None of the numbered claims needs a lower bound at every bit length.

## Checks and limits

[Lean](Budget.lean) checks the size bands, available space, exact fill counts and the dense solvability equivalence given an adjustable coordinate. [Five reports](Budget.log) use only standard axioms. The grid application, extension to fixed atoms and exponent conversion are written arguments. [Finite controls](lengths.py) count nested table lengths, check 1,422,983 parameter choices, compare all attainable right-hand sides in 2,560 small signed examples over moduli two through six and check 450 grid budgets. Compare [the output](lengths.log). The [previous encoding checker](../../model-quantifiers/sizes.py) also reproduced its [log](../../model-quantifiers/sizes.log). No upstream rebuild was used.

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Budget.lean
python3 -I -B lengths.py
~~~

[overview]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/README.md#L11
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/tex/intro.tex#L13-L27
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Statements.lean#L34-L66
[table]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Definitions.lean#L222-L239
[linear]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Definitions.lean#L251-L282
[pair]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Theorems.lean#L30-L44
[signs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Construction.lean#L56-L77
[laws]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Systems.lean#L42-L70
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/GridFamilies.lean#L75-L91
[atoms]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/SmallOrbits.lean#L95-L114
[run]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/LowerBound.lean#L24-L67
[same]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/LowerBound/SameRun.lean#L7-L12
