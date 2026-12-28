# Note 195 · Taking the normal core can erase a positive limit

**Starting at the 4,096-sheet example in [finding 55](../../additional-checks/Graph-covers.md), there is a descending tower with positive limiting normalized nullity whose normal cores have limit zero.** This uses the same grid matrix over the 64-element field. Passing to a regular cover and using its limit would be an invalid way to close the gap in the [ring illustration][idea].

The [paper’s Theorem 1.2][main] survives. It requires normality in the original free group at **every** level. Of the two towers here, only the cores meet that requirement. Also, the [direct propagation argument](../../audit-dec27/ring195/README.md) gives the ring bound on the irregular covers themselves, without passing to the core.

## The tower and its limits

Write $H$ for the grid group, $N_m$ for its congruence subgroups starting at $N_2=H$, $D_m=[H:N_m]$ and $L=\lim_m\nu(N_m)$. Here $\nu$ counts independent solutions per sheet, using the [same equations][equations] on right cosets $Yg$ for a subgroup $Y$ that need not be normal. Put $d=2048$ for the ring length. The polynomial degree bound stays 16.

Let $n=2^{m-2}$. The extra labels are triples $(i,j,t)$ with $i$ modulo $d$, $j$ modulo 2 and $t$ modulo $n$. Use the [free rectangle generators][basis] and the same enumeration as in the [original example](../../additional-checks/note195_ring.py). Write $A=\{1,\ldots,32\}$.

* For crossings in $A\times A$, apply $\sigma$. Advance $i$ by one, adding one to $t$ only when the old pair $(i,j)$ is $(d-1,0)$.
* At $(33,33)$ apply $\tau$, which flips $j$ just at $i=1$.
* All other generators fix the labels.

There is one $\sigma$-cycle of length $dn$ on copy zero, and $n$ cycles of length $d$ on copy one. The switch joins all of them. Let $Y_n$ stabilize $(0,0,0)$, and let $W_n$ be the permutation image. It is a 2-group. On the old pairs the image consists of cyclic rotations and independent bit flips. The kernel on these pairs acts by translations of the $t$ fibers. The switch fixes the base label but moves other labels, so the stabilizer is nonnormal.

Set $T_m=Y_n\cap N_m$ and $C_m=\operatorname{core}_H(T_m)$, the intersection of all its conjugates in $H$. Because $N_m$ is normal, **at every level**
$$
C_m=\ker(H\to W_n)\cap N_m.
$$
Reducing $t$ modulo the earlier modulus respects both generators. Both towers descend and have 2-power indices. They begin with the original switched cover and its regular core respectively. Both have trivial intersection and are Farber, meaning the proportion of fixed sheets of each nonidentity word tends to zero. In fact that proportion is eventually zero because every conjugate at level $m$ lies in $N_m$.

The [orbit formula](../../normal-chains/Normal.md#2-an-orbit-formula-for-the-original-matrix) gives the following values.

| Subgroup | Number of sheets | Normalized nullity |
| --- | --- | --- |
| $T_m$ | $2dnD_m$ | $((n+1)(\nu(N_m)-1)+1)/(2dn)$ |
| $C_m$ | $\lvert W_n\rvert D_m$ | $(\nu(N_m)-1)/(dn)+1/\lvert W_n\rvert$ |

Indeed there is one exceptional crossing and one joint orbit. For the first action the number of $\sigma$-cycles is $n+1$. For the regular action it is $\lvert W_n\rvert/(dn)$. After deleting the switch condition the earlier lemma gives one congruence solution per cycle. Restoring it identifies the values on that whole fiber across all cycles, costing $D_m$ dimensions for each cycle after the first. At $m=2$ this recovers $2\cdot289-1=577$ dimensions for the irregular example.

Thus the two limits are **$(L-1)/4096$ and zero**. The [degree improvement](../../grid-covers/Degree.md) gives $L\ge4$. The [previous calculation](../../normal-chains/Normal.md#3-what-happens-to-the-example-in-finding-55) kept the finite switched action fixed as $m$ increased. Here the cycle lengths and counts change with $m$. The [earlier interval result](../../grid-covers/Towers.md) does not specify the limit of the corresponding cores.

## A second check without the orbit formula

**The cores unwind farther.** Count the signed number $s$ of $\sigma$ steps in a word. A word acting trivially has $d\mid s$. Follow two labels starting at the same angle with opposite bits. Their bits remain opposite. At each forward or backward wrap exactly one label changes $t$, with the corresponding sign. Hence their total change is $s/d$ modulo $n$. A trivial permutation forces $dn\mid s$. So $C_m$ lies under the ring of length $dn$, giving $\nu(C_m)\le1024/(dn)$ by [the upstream result][ring]. Nonnegativity forces limit zero.

**The inactive cycles retain many solutions.** On each short cycle independently put a congruence solution vanishing on the full fiber over $(33,33)$. Use it at every label of that cycle and put zero on the long cycle. This satisfies even the switch and leaves at least $nD_m(\nu(N_m)-1)$ degrees of freedom. Dividing by $2dnD_m$ gives a lower bound of $3/4096$ throughout. This product calculation works even before checking transitivity. Each orbit on the product of labels and congruence sheets contains the base label and has stabilizer there $Y_n\cap N_m$ by normality of $N_m$.

Convergence follows separately from monotonicity. At each step both subgroups contain the next normal core of 2-power index. In the resulting finite 2-group, refine the inclusion by normal steps of index two. For each step the fixed vectors in the upstairs solution space are the downstairs solutions, and the involution minus identity squares to zero. Thus at least half the dimension is fixed and the normalized nullity cannot increase. This is the [relative version](../../grid-covers/Towers.md#2-monotonicity-and-a-limit-attached-to-a-finite-cover) of the paper’s monotonicity argument.

The only strengthening used for positivity is $L\ge4$. To check it, in the [alternative digit argument](../../grid-covers/Degree.md#2-a-digit-bound-rules-out-the-top-degree) take interpolation degree $D$, $k=16mD+1$, $P=64^k$. Each nonidentity conjugate factor is divisible by the series variable $z$, so fewer than $m$ can occur in each nonzero matrix product. The transverse exponent $b<P$ has base-64 digit sum at most $8(m-1)D$. An along-line exponent at least $16P$ would force $b\ge P-8D$, with digit sum at least $63k-8D$, impossible. The [root operation][root] therefore leaves degree at most 15. Multiplying the separate extensions by linear interpolation factors in each coordinate allows all four fibers over a two-by-two rectangle to be prescribed independently.

For completeness, the image size used in the finite checks is $\lvert W_n\rvert=d\,2^d n^{d+1}$. The old image has size $d\,2^d$ by conjugating the switch around the ring. A translation in the kernel of the map to the old image has the same sum of the two increments at each angle by the two-label argument. This leaves at most $n^{d+1}$ choices. The permutation $\sigma^d$ realizes a common sum of one. Conjugating it by $\tau$ and dividing by the original gives opposite unit increments at angle one. Conjugating that difference by powers of $\sigma$ supplies the independent differences at all angles.

## Does intersecting with the congruence chain remove the obstruction?

No. In fact $N_m$ maps onto $W_n$, even with an extra independent bit recording the parity of generator $(34,34)$. This also shows that neither tower eventually enters every normal subgroup of 2-power index. The [cofinality condition][cofinal] fails already for the kernel of that bit.

Here is a direct proof. The image of $H$ on the labels and bit is $W_n\times(\mathbb Z/2)$ since the extra generator fixes the labels. If the image of $N_m$ were proper, the nontrivial quotient 2-group would map onto $\mathbb Z/2$. We would obtain a nonzero character $\chi:H/N_m\to\mathbb F_2$ whose values on the rectangle generators vanish outside $\{1,\ldots,34\}^2$.

Choose a crossing in this square with value one. Take a congruence solution $w$ whose sum over the chosen fiber is one, using [Proposition 5.1][extension] and left translation. Multiply by the two Lagrange indicators selecting this crossing in the square. The resulting weight has line degrees at most $16+33=49$. Its sum along each line vanishes by the field power sums. At the crossing with column sheet $g$ and row sheet $g\gamma_{ab}$ the difference of their character values is $\chi(\gamma_{ab})$. Sum this difference times the weight over all lifted crossings. Grouping by lines gives zero. Grouping by base crossings gives one. This contradiction proves surjectivity. In particular, some element of $N_m$ acts trivially on all labels and toggles the extra bit. It belongs to $C_m\le T_m$ and is outside the fixed index-two kernel.

Consequently $T_m$ still has the full nonnormal stabilizer as image in $W_n$. For $n\ge2$ the word $\sigma\tau\sigma^d\tau\sigma^{-1}$ fixes the base label by first moving it to copy one (right action). Lift that permutation in $N_m$. Its signed count is $d$ modulo $dn$ by the two-label argument. Thus the tower always covers the original ring of length $d$ but never the ring of length $2d$. The first term follows by nesting. Only the cores meet the increasingly strong winding hypotheses used above.

## What the actual theorem needs

The [paper’s three chains][paper] use $N_m$, $N_m\cap K_m$ and $N_m\cap K_j$ for fixed $j$. The [Lean proof][formal] obtains the upper bound directly from the trace kernel, and the lower bound by lifting unnormalized solutions and bounding index growth. It never transfers an upper bound from a core to a larger subgroup. The intersections are already normal in the ambient group. Our positive tower fails [the formal definition][residual] of a residual chain. The two limits here concern the construction field before the paper’s change of scalars.

## Checks

Run **python3 -B core.py** and compare [the transcript](core.log). The [script](core.py) enumerates six small permutation groups, checks winding residues and stabilizers, and checks all sheets and projection maps at the original ring length through $n=16$. The reported grid dimensions use the cycle formula before intersection with $N_m$. It also checks the 34 interpolation indicators and the 50 field power sums. We reran [the original standard-library Lean and field checks](../../audit-dec27/ring195/replay.sh) and [the digit checks](../../grid-covers/degree.py). Their transcripts matched. We did not rebuild the upstream project or the earlier native dimension proof.

The additional [Lean check](Winding.lean) tracks both markers through arbitrary words, allowing signed powers of the turn. It derives divisibility by $dn$ from their return and checks the displayed stabilizer word separately. Run **lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Winding.lean** and compare [the four reports](Winding.log). Matching this integer model to the permutations, the subgroup and dimension arguments and the limits are written proofs.

[idea]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/idea.tex#L3-L14
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/intro.tex#L18-L24
[equations]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Matrix.lean#L20-L33
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L93-L102
[ring]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L139-L147
[root]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Root.lean#L50-L71
[cofinal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L57-L60
[extension]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions.lean#L50-L72
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L118-L125
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L31-L82
[residual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L36-L43
