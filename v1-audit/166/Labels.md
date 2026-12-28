# Note 166 · How much information must adjacent cells share?

**All $2s$ bits can be necessary for the construction in Proposition 3.5.** For every $h\ge2$ we give a machine recognizing liveness on the full Boolean matrix alphabet. Every noninjective linear projection applied uniformly to the [cut vectors][cuts] makes some live word pass the test for nonacceptance. The failure occurs even on the special test words used to build the cover.

This establishes sharpness for projecting the specified local relations. A different machine for the same language or a different system of equations can use less space. The [actual proof][main] keeps all $2s$ bits and both lower bounds survive.

## The exact test for a projection

Use [the paper's transitions][model] with the [formal end conditions][machine]. A cut after cell $j$ has two copies. The left cell supplies its own labels and its guesses for the next cell. The right cell supplies its guesses for the previous cell and its own labels. Each half contains $s$ bits. At the outer markers the unused guesses impose no condition. This also works on the empty word, with a single cut.

Apply a fixed linear map $P$ to each copy before matching the copies, retaining the [initial scalar][scalar]. Thus their difference $z_j$ can be any vector in $\ker P$. Write $L_p,R_p$ for the coordinates of the first and second halves indexed by state $p$. On a move crossing this cut, the two **actual** configuration labels differ by

* $z_j[L_p]$ on a left move into state $p$,
* $z_j[R_p]$ on a right move into state $p$.

A stationary move preserves the label. Conversely these rules recover all [local equations][cell] by taking each guessed neighbor vector equal to the actual neighbor vector plus the relevant half of $z_j$.

On an accepting word, a false certificate exists exactly when the $z_j$ can be chosen so that the sum of these differences is one along the accepting run and zero around **every** directed cycle. Necessity follows by addition over the binary field. For sufficiency, set accepting terminals to zero, assign arbitrary bits to rejecting terminals and one vertex of each cycle, and propagate backwards. Determinism gives each configuration only one future. The cycle sums ensure consistency, and the run sum sets the initial label to one. For any nonaccepted word, even a loop, zero differences already work by assigning one precisely to configurations that never accept.

In particular, dropping a single coordinate fails exactly when some accepting computation uses that direction and target state. Set its difference to one only at the crossed cut. That transition's target configuration cannot lie on any cycle, and the accepting computation cannot visit it twice. For mixed linear combinations, the cycle condition can matter.

## A machine that needs every direction

Let $H$ be all $h$ lanes, $U=\{0\}$ and $i=h-1$. Use all Boolean matrices as letters, as permitted in [Theorem 1.1][theorem]. The ordinary states are the $m=2^h-1$ nonempty subsets of $H$. Add two tagged copies $U^*,H^*$, so $s=m+2$. For nonempty $X$, let $T_X$ have every row equal to $X$. Choose a distinct matrix $C_p$ for each state $p$, with all rows nonempty and the first two rows distinct. There are at least $m(m-1)\ge s$ choices.

Start in $H$. The left marker moves right in $H$ and the right marker accepts. On a letter, normally move right in the image of the current subset, ignoring any tag. For an empty image, stay forever in the current state. There are two exceptions.

1. In ordinary state $X\in\{U,H\}$ on $T_X$, move right in $X^*$.
2. In $X^*$ on $C_p$ with $p\ne X$ (the ordinary state), move left in $p$.

A tag reached by moving right always follows $T_X$. The left step therefore lands on $T_X$ in a state other than ordinary $X$. It returns right in ordinary $X$, which processes $C_p$ normally. This proves the subset simulation for every word. It also rules out nonstationary cycles anywhere in the configuration graph. Every right step eventually leads to a further right step beyond the arrival cell, a halt or a stationary loop. A nonstationary cycle would need a right step.

Put $E=E_{ii}$. Test words have the form $EwE$, so they are live exactly when $w$ connects $i$ to itself. For each marked cut below, add the basis vectors for the crossings of that cut on the accepting computation. The bar marks the cut.

| Word | Sum of crossing vectors |
|---|---|
| $E\,T_Y\mid T_H\,E$ for each ordinary $Y$ | $R_Y$ |
| $E\,T_X T_X\mid T_H\,E$ for $X=U,H$ | $R_{X^*}$ |
| $E\,T_X T_X\mid C_p T_H\,E$ with $X=H$ unless $p=H$, then $X=U$ | $R_{X^*}+L_p+R_X$ |

After $E$ the subset is $\{i\}$, different from $U,H$. All displayed words are live. The first two rows give every right coordinate, and subtracting them from the last row gives every left coordinate. Hence the vectors span all $2s$ dimensions. Any nonzero kernel vector has dot product one with at least one row. Use it only at the marked cut of that word. All cycles are stationary, so the exact test gives a false certificate.

## Why unreachable cycles matter

At $h=2$ take the ordinary three-state subset machine, with no tags or exceptions, and add an unused state $b$. In $b$ move right from the left marker and left everywhere else, always remaining in $b$. On $EE$ the accepting path crosses right in $H,\{1\},\{1\}$. Take $\ker P$ spanned by $R_H+R_b$. Only the first cut can change the run sum. But the two-step cycle in $b$ across that cut forces its difference to zero. Changing $b$ to halt and reject everywhere leaves the language unchanged and now the projection gives a false certificate on $EE$.

## Effect on the cover and checks

With the identity map, all differences vanish. On the [singleton contexts][test] $t_u w t_v$, solvability is therefore exactly the absence of the entry $(u,v)$. Enlarging the middle relation preserves every solution by retaining both boundary vectors. Consequently the larger relation has the smaller matrix, and equality gives [a unique matrix][unique]. Neither this argument nor the [formal reconstruction][label] requires halting on rejected words.

The [checker](labels.py) solves the local equations by binary elimination. It compares 400 one-state tables on 15 words each, including 2,250 divergent runs. It checks the five-state example against Boolean products on all 69,905 words through length four. On the ten displayed instances for two lanes it tests 10,240 systems, ruling out all 1,023 nonzero kernel directions. It also checks the hidden cycle. Run `python3 -I -B labels.py | diff -u labels.log -` for the [transcript](labels.log). The general projection argument is written, with no Lean formalization of the added examples.

[cuts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Labeling.lean#L45-L65
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Main.lean#L24-L43
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/relations.tex#L5-L9
[machine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Definitions.lean#L25-L61
[scalar]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Definitions.lean#L125-L137
[cell]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Labeling.lean#L14-L25
[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/intro.tex#L26-L28
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Equations.lean#L33-L61
[unique]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Cover.lean#L15-L31
[label]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Labeling.lean#L68-L109
