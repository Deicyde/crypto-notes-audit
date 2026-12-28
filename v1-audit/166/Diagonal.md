# Note 166 · Does the state bound depend on replacing the two lifts?

**Both published bounds hold without that step.** In [Lean](Diagonal.lean) we kept the two linear relations unchanged as we passed to fewer lanes. We recovered [Theorem 1.1][main] and [the better exponent at the end of Section 5][better]. For the same hypotheses we also proved

$$
s\ge 2^{7(h-6)/24-1}.
$$

Here $h\ge2$ counts lanes, and $s$ counts states of a deterministic two-way machine recognizing the words with a path across all layers. Its alphabet contains the four specified matrices. It may turn arbitrarily and run forever on rejected words. At $h=54$ the original two inequalities imply at least 64 and 3,044 states respectively. The new one implies at least 8,192. These are lower bounds, with no claim that a machine attains them.

## The possible obstruction

A word has a Boolean matrix describing which lanes it connects. Its [linear relation][equations] describes which labels at the two ends are compatible. A relation representing a particular matrix is called a lift. A [cover][cover] requires composition to work, every needed elementary matrix to have a lift and inclusion of relations to reverse inclusion of matrices. The loss of a step counts how many independent fixed vectors are lost, measured by the codimension of the intersection inside the previous fixed space.

Both upstream derivations invoke [the same restriction argument][original]. It replaces two lifts by others on a smaller set of lanes and bounds the resulting loss. Simply deleting a lane from each matrix can destroy composition. For instance, the two factors that add $u\to z$ and $z\to v$ each become the identity after deleting $z$. Their product still has $u\to v$ when restricted. This happens in the actual construction.

## Why the original lifts suffice

The induction compares **completed stages**. A stage consists of loops except at the hub $z$, plus some edges from a source set to a disjoint target set. Let $K$ be the retained lanes and let $D$ be the discarded targets. Work with all matrices satisfying two rules.

1. Edges out of $K$ end in $K$ or $D$.
2. Edges out of $D$ end in $D$.

These matrices are closed under multiplication. A path between retained endpoints cannot leave $K$ and return, so restricting to $K$ preserves products. All stages satisfy the rules. We take all lifts in the old cover whose matrices satisfy the rules and map them to the restricted matrices. This preserves the reversal of inclusion. Every elementary matrix on $K$ [extends by zero][extend] to an elementary matrix satisfying the rules, so no required lifts are missing.

Keep both endpoints of the next edge, discard the hub, and delete an endpoint of each earlier edge. The two stages now restrict to the identity and the identity plus the new edge. The old relations still represent them. Idempotence is unchanged and the loss is **exactly** the original loss. The proof uses neither the general [replacement lemma][replace] nor a claim about projecting individual letters. [The hub checks](Hub.md) include an alternative using extensions by identity.

## Checking the induction and all its starting cases

Write $C(h)$ for a guaranteed integer lower bound on the [loss of one edge][cost] in every cover with at least $h$ lanes. It starts at one. With $n$ sources, $n$ targets and a hub, number the sources and targets from zero. Add edges in order of increasing $i+j$, breaking ties arbitrarily. Every earlier edge has a strictly smaller coordinate. Dropping the hub, sources before $i$ and targets before $j$ therefore suffices.

The [common fixed-space estimate][budget] and [sum of step losses][chain] give the following rule when $h\ge2n+1$. If $x$ is the loss under test, then

$$
2nx\ge\sum_{0\le i,j<n} C(h-i-j-1).
$$

The formal proof rounds **after** adding the integer costs. At seven lanes, nine steps of cost one give $6x\ge9$. This starts the following sequence.

| Lanes | Side $n$ | Lower bounds on step costs | Conclusion |
|---|---|---|---|
| 7 | 3 | Nine at 1 | $x\ge2$ |
| 9 | 4 | Three at 2 and thirteen at 1 | $8x\ge19$, hence $x\ge3$ |
| 12 | 3 | Six at 3 and three at 2 | $6x\ge24$, hence $x\ge4$ |

Those bounds persist at larger lane counts. Together with $C(h)\ge1$ they cover $2\le h\le12$ for the target $2^{7(h-6)/24}$. At 13 lanes we can first use a square of side six. The largest deletion is 11, leaving at least two lanes. Put $q=2^{-7/24}$. Lean checks $(49/60)^{24}\le1/128$ and

$$
\sum_{0\le i,j<6}q^{i+j+1}\ge\sum_{0\le i,j<6}(49/60)^{i+j+1}\ge12.
$$

Inserting the inductive bounds at all 36 steps proves $x\ge 2^{7(h-6)/24}$. The loss is at most the dimension, which is $2s$ in the [stated system of equations][system]. This gives the new bound. Its exponent exceeds the paper's improved exponent. For the original integer estimate, $7(h-6)/24\ge\lfloor(h-2)/7\rfloor$ for $h\ge10$. We use the nine-lane calculation at nine and the unit cost below nine.

## How much room is in the comparison?

For the [published five-by-five comparison][five] the lower approximation $41/50$ to $2^{-2/7}$ gives a sum between $10.021$ and $10.022$. For side six, $49/60$ gives a sum between $12.019$ and $12.020$. The [exact arithmetic](margins.py) verifies the strict inequalities, the starting cases and the example at 54 lanes. See [the output](margins.log).

There is a limit to improving the exponent by changing this rectangle. Write $S_k(q)=1+q+\cdots+q^{k-1}$. The [ordering argument](Hub.md) bounds the sum on an $m$ by $n$ rectangle by $qS_m(q)S_n(q)$. The budget is $m+n$. Since $2S_m S_n\le S_m^2+S_n^2$, some square must work if any rectangle works. For $q=0.81640$ only the square of side six reaches its budget. For $q=0.81639$ none does. The checker compares sides 1 through 12 exactly. For every larger side the sum is below $q/(1-q)^2<26$. Monotonicity and integer powers then put the best exponent in this exponential comparison strictly between **0.29265 and 0.29267**. This last argument concerns the fixed rectangle and deletion rule. It places no upper bound on the true state complexity.

## Dependencies and reproduction

The [transcript](Diagonal.log) checks 48 selected declarations at four roots. The two [upstream bounds][bounds] reach 25 and 24. Our conditional proof reaches 26 and the unconditional proof reaches 31. The new proof bypasses 14 selected declarations used by one or both old proofs, including the entire step using replacement lifts, the seven-lane doubling and the five-by-five induction. It shares 16 selected declarations with both published proofs. In particular, it still relies on [the labeling equations](Labels.md), [the choice of permutation lifts](Fixed.md) and the common fixed-space count. The separate written arguments and finite checks address those dependencies.

The proof `audit_transfer` assumes the published proposition `DeterminismGivesEquations` and gives both exact [formal conclusions][statements] plus the new bound. The proof `audit_both` supplies the [upstream proof of that proposition][coordinate]. We adapted parts of the upstream row calculation and arithmetic to the new construction. All 20 axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.

[The extractor](automata.py) reads 26 pinned module bodies, including 16 from Note 166. We checked them against the Git objects, replaced imports with one Mathlib import and scoped each body separately. We compiled that combined module and imported it into the audit file. This does not retest the original module boundaries. Run [the replay](replay.sh) with `sh replay.sh /path/to/crypto-notes`, Python 3.10 or later, Lean 4.34.1 and an absolute `LEAN_PATH` for the project's Mathlib dependencies. After the initial run with cached imports, we reran with normal imports. The Lean transcript and all four Python logs matched byte for byte.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/intro.tex#L21-L30
[better]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/doubling.tex#L106-L111
[equations]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Equations.lean#L16-L66
[cover]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Cover.lean#L15-L30
[original]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Doubling.lean#L153-L178
[extend]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Elementary.lean#L29-L55
[replace]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Cover.lean#L100-L135
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Doubling.lean#L16-L28
[budget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Doubling.lean#L232-L249
[chain]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Doubling.lean#L180-L214
[system]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Statements.lean#L65-L76
[five]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/BetterExponent.lean#L74-L104
[bounds]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Main.lean#L21-L43
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Statements.lean#L15-L25
[coordinate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Main.lean#L144-L151
