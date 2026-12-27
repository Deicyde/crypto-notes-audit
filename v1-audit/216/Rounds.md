# Note 216 · Keeping every message entry above −5

**Finding 58 still separates the two tests on identical tables. The actual Lean data admit a smaller repair.** Keep the entries for messages −4 through +5 at each of the 52 ordinary steps and every rounded blend in the certified schedule. Fill only the −5 entry using an existing rounded density table. This gives finite rational tables for the [printed Lemma 7.6][paper] with all four lower bounds used by Lean. The [earlier repair](../../findings-56-58/Transport58.md) allowed every higher tail to change and iterated a new mathematical update. The construction here needs no new Gaussian sums.

## What the kernel checked

[Order.lean](Order.lean) uses the actual saved red and blue states. For each color and every adjacent pair $P,Q$ from state 0 through state 61, it calls the upstream [exceeds comparison][exceeds] with target the eleven packed tails of $Q$, both inputs $P$, and parameter zero. **All 122 comparisons pass.** These include the full mass and all ten higher thresholds. The [comparison theorem][compare] bounds the actual tail of $P$ by the corresponding packed target. A [packed tail][tail] can round down, so success implies the actual tail of $P$ is at most the actual tail of $Q$. The comparison theorem handles points outside the stored rows as well.

[Floor.lean](Floor.lean) tests both final states against eleven copies of the program’s [rounded density table][cap]. Applying the same comparison at −5 bounds the total by this rounded value at every point. By the order checks this holds at every earlier state too, and therefore at every convex blend between consecutive states. These are new comparisons on the saved data. They do not follow from the three segment inequalities alone.

## A single rational fill

Use integer grid coordinates in Lean’s units, which multiply the paper masses by $\delta=1/32$. Write $d(x,z)$ for the value of [densityTable][density] on $|x|\le176,\ |z|\le352$, and zero outside. Use the actual [decoder][decode], including its zero cases. This box contains all saved entries, since the [stored rows][save] require $-80\le x+z<80$ and the decoded columns require $-176<x\le176$. It contains every argument $(i,j+y)$ and $(j,i+y)$ of the [restricted sums][box] as well.

For each saved state $P$ use

$$
\widehat P_m=P_m\quad(m>-5),\qquad
\widehat P_{-5}=d-\sum_{m>-5}P_m.
$$

The new entry is at least the old one. The total is at most the required Gaussian cap. The empty starting state becomes mass $d$ at −5, resolving the [actual first-round failure](../../findings-56-58/Transport58.md). Filling commutes with affine blending because the same $d$ is used throughout. Every actual entry in these units is a multiple of $1/(10^6\,2^{40})$.

## Why the printed round works

Let $R_m(A,B)$ be the scaled right side of (7.7) with left and right tables $A,B$ and only $i,j,y$ restricted to the box $[-176,176]$. It is symmetric and bilinear by exchange of $i,j$ and the symmetry of the message update. Dropping the other nonnegative terms is safe.

For any saved input pair $P,Q$, the program’s higher-threshold target is bounded by $R_m(\widehat P,\widehat Q)$. The key is to compare **before** the proof enlarges the pinned term to an exact Gaussian density.

* For an unpinned label, [the bound on the program terms][unpinned] uses the original entries. Filling only increases each entry.
* For a pinned label the message ignores its inputs. Summing the completed terms over both messages gives the product of the two rounded totals. These are exactly the inputs to [pinnedTerm][program], and the [pinned calculation][pinned] bounds the program’s retained term from above by the corresponding grid sum.
* The [bound on the stored sums][tables] and [addition of the two parts][combine] apply pointwise. After scaling, the inner factor is $\kappa^2\delta$ times the Gaussian density on both sides. The outer factor in [Lean][grid] is $\kappa^2\delta$ versus $\kappa\delta$ in the paper, in the safe direction.

Thus all [52 plain steps][run] work after filling. For a compressed segment let $p,q$ be the tails of its two endpoints at the chosen output coordinate and threshold. Write $L(t)=(1-t)p+tq$. The [three checks][segments] bound $L(a_0),L(a_1),L(a_2)$ by the respective completed sums $R(P,P),R(P,Q),R(Q,Q)$, with hats suppressed. At the current blend $t$, bilinearity and the nonnegative coefficients give the next tail allowance at least

$$
L(u),\qquad u=(1-t)^2a_0+2t(1-t)a_1+t^2a_2.
$$

The [actual rounded advance][advance] obeys $0\le t'\le1$ and $t'\le u$. The new data check gives $p\le q$, so $L(t')\le L(u)$ even for $u>1$. The extrapolation is used only as a scalar inequality. It need not be a nonnegative table. [Segment.lean](Segment.lean) verifies this argument over the reals.

The [nine segments][schedule] finish at round 238. The [stored-round labels][stored] record which outputs of the separate plain generator supplied the endpoints. They differ from these certified times. In the last segment $a_2=1.000150$, so $q\le L(a_2)\le R(Q,Q)$. Repeat the completed final state twice. This verifies both missing transitions directly, without assuming that any valid lower table can be held fixed.

## Final edge and limits

At each end the [program groups terms][kinds] by the message sent and the reply needed. At a pin both are independent of the two incoming messages. Their total contribution is again the product of the two rounded densities. Unpinned entries only increase. The [edge sum over kinds][edge] therefore fits inside (7.8) with the same $\kappa^2$ factor. For blue reflect both grid coordinates and exchange labels. Gaussian endpoint ties have zero probability. Negating the integer scores changes a majority of nonpositive scores into a majority of nonnegative scores, exactly [the paper’s convention][color] for $\eta=-1$.

This preserves the [four checked numbers][numbers] sufficient for [Theorem 1.1](../../findings-56-58/Endpoints.md). It does not recover the stronger printed decimals or identify the two generators. The separate [truncation estimate](README.md) is unaffected.

## Reproduction

With Lean 4.34.1 in the note’s built environment, run the following from this directory. The first two files need the compiled numerical modules through Bisection.Run.Segments. The third uses Mathlib.

~~~sh
for name in Order Floor Segment; do
  lean -j1 -DElab.async=false -s65536 "$name.lean" | diff -u "$name.log" -
done
~~~

Compare the reports for [order and timing](Order.log), [density](Floor.log), and [interpolation](Segment.log). This pass reused the compiled numerical modules from the [earlier replay](../../findings-56-58/run-numerical.sh) after checking their source copies against the pin. The new comparisons and scalar inequalities were kernel checked. Their interpretation via the cited upstream lemmas and the passage to the printed sums are written deductions. No probability modules were rebuilt.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L104-L119
[exceeds]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Certificate/Program.lean#L85-L90
[compare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Certificate/Comparison.lean#L10-L60
[tail]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Certificate/RoundBounds.lean#L17-L36
[cap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Certificate/Values.lean#L159-L166
[density]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Certificate/Tables.lean#L37-L53
[decode]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Certificate/Values.lean#L52-L89
[save]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Certificate/Program.lean#L64-L83
[box]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/GridSums.lean#L14-L27
[unpinned]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Certificate/RoundBounds.lean#L67-L90
[program]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Certificate/Program.lean#L23-L54
[pinned]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Certificate/RoundBounds.lean#L114-L126
[tables]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Certificate/TableBounds.lean#L176-L185
[combine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Certificate/RoundBounds.lean#L128-L150
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Grid.lean#L18-L33
[run]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run.lean#L16-L53
[segments]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Segments.lean#L67-L85
[advance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Certificate/Soundness.lean#L64-L92
[stored]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run/Schedule.lean#L5-L14
[schedule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run/Segments.lean#L11-L36
[kinds]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Certificate/LastStep.lean#L19-L35
[edge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Certificate/LastStepBounds.lean#L38-L58
[color]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L26-L41
[numbers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run/Numbers.lean#L13-L27
