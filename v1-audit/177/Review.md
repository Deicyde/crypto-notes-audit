# Note 177 · Can the different deletion decisions accumulate?

**The two procedures keep at least 59/64 of all rows in common** through the entire node budget of [Theorem 3.4][many], provided every node meets its score cap. This bound holds for any such sequence of scores, before imposing the covering requirement. It is stronger than showing separately that the two remaining sets are large. Finding 57 leaves both main lower bounds intact.

## What the example disproves

At a fixed score and fixed remembered labels, a [weighted distribution][weighted] can meet all the probability bounds even though **no** [uniform subset][paper] can. In the [six-position example](../../finding-57/weighted_rows.log), a uniform subset must contain at least 46,656 of 46,658 rows. Keeping two, three or four exceptional rows permits zero, one or two ordinary deletions, respectively. Their overlapping prescriptions force at least one, three or six distinct deletions. The [first-leaf example](../../finding-57/First-leaf.md) and [refutation example](Rows.md) show that the disagreement reaches actual decisions. At that first leaf it can affect nearly all rows **inside the triangle**. The theorem counts losses among all rows.

The concern is that deleting different rows now could invalidate different witnesses later. Fix the same node order in both runs. At each step let $U$ be the incoming rows under uniform sampling and $P$ those under arbitrary probabilities. Initially $U=P$. If $U\subseteq P$, every [shift certificate][shift] in $U$ still works in $P$. For each required shift, keep the *same* witness subset with its uniform law. Enlarging the available pool does not change the probabilities on that subset. The row's score is unchanged. Induction gives $U\subseteq P$ after every step. In fact $U$ is the intersection of the survivors over all choices between the two rules, since the always-uniform run is itself allowed.

## How much survives the stricter test?

Write $2r=LM$ for the number of labels. Use [the actual parameters][parameters] $w\ge4$, $N$ vertices, $M$ potentials, score cap $R=M/[w(4N+2)^w]$ and at most $D=2^{w-3}$ nodes.

1. **Failure to attain a score.** For an arbitrary incoming pool, let $Z$ be the rows that fail even without shifting. If its ambient fraction exceeds $2^{-w-1}$, maximize $r^{|I|}$ times the ambient fraction of $Z$ matching a prescription on $I$. The value is at most $2^{-|I|}$, so comparison with the empty prescription gives $|I|\le w$. Each extension by $j$ labels cuts the matching count to at most $r^{-j}$ of the old count. Uniformly sampling those matching rows thus witnesses attainment for the least-scoring one, a contradiction. This uses [the maximizing argument][maximum] with width $w+1$, since exactly $w$ pins are allowed.

2. **Failure to shift.** Otherwise choose attaining pins $I$. Failure implies the prescription is lowest for some nonempty $C\subseteq I$ at that score. In each class under common shifts of $C$, at most one prescription is lowest. Shifting it to the bottom of the class puts some $u\in C$ at potential zero. This gives [the bound][lowest] $|C|/M$ per score and pair $(I,C)$. Count triples $(I,C,u)$ directly. Record $u$, then the other members of $I$ in increasing order with one bit each indicating membership in $C$. Pad to length $w-1$ with blanks. There are at most $N(2N+1)^{w-1}$ records. Thus the additional loss is at most

$$
\frac{R}{M}N(2N+1)^{w-1}
=\frac{N}{w(2N+1)2^w}
\le \frac{1}{16Dw}.
$$

The first charge is $1/(16D)$. The sum is at most $5/(64D)$, even when $w=4$. After $D$ steps at least $59/64$ of the original rows survive every run. The [column procedure][induction] is identical in both and leaves at least $1-D4^{-w}\ge127/128$.

## Why this suffices at the two main applications

For the uniform run one can reuse Lean's [forgetting step][forget] directly. Use its weighted conclusion on the **current uniform pool**, then restrict to the rows passing the uniform test. [Harmlessness is preserved under restriction][mono]. The [extension proof][extension] only requires a law with the given caps. A uniform subset supplies one. At the end, the two densities exceed one half, contradicting [coverage][contradiction] if every node has at most $R$ scores. No conversion from a weighted witness back to a uniform one is used.

* [Theorem 1.1][cp]. Each ordinary step is valid semantically. For two-premise semantic proofs the [line map][lines] charges at most $vB+1$ scores for $v$ variables and coefficient bound $B$, independent of the right side. With $\ell=\lceil\log_2 w\rceil$ and $k=8w\ell$, the printed strict cutoff $2^{k/3}$ fits $B=2^{3w\ell}$. The [proof][cpuse] has $v\le180m$ and eventually $vB+1\le2^{k/2}\le R$. Thus [both versions][cpfinish] need more than $D$ lines.
* [Theorem 1.2][circuit]. A Boolean wire has at most two values. [The conversion][wire] counts up to $m+2$ extra wires for inputs and constants, so a circuit with $s$ gates satisfies $s+m+2>D$. The [final estimate][game] absorbs that overhead, giving $s\ge2^{w-4}$ for large $w$.

Here $m$ counts clauses for proofs and input bits for circuits. [Both sizes][sizes] satisfy $m^{1/10-\varepsilon}\le w-4$ eventually for each fixed $\varepsilon>0$. This recovers the printed exponents. The upper bounds use separate constructions.

## Reproduction and limits

Run these commands here and compare the [Lean](Common.log) and [Python](codes.log) transcripts.

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Common.lean
python3 -B codes.py
~~~

[Common.lean](Common.lean) proves the inclusion and intersection statements for abstract support tests, the incidence inequality after clearing denominators, and the cumulative bound given the per-step estimates. [The finite check](codes.py) enumerates the incidence codes through nine vertices and checks the indicated ranges of standard parameters. The general counting argument and its application to the source are by hand. We also reproduced the [three earlier Python and three Lean transcripts](../../finding-57/README.md#reproduction) and [the line check](row_lines.log) byte for byte. This review did not rebuild the full upstream development.

[many]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/game.tex#L50-L54
[weighted]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/SpreadRows.lean#L14-L22
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L7-L25
[shift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Shifting.lean#L28-L34
[parameters]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L136-L153
[maximum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/SpreadRows.lean#L26-L63
[lowest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Shifting.lean#L38-L64
[induction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L67-L91
[forget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L53-L65
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L23-L41
[extension]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Extension.lean#L163-L186
[contradiction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L93-L123
[cp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/intro.tex#L12-L18
[lines]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/SmallCoefficients.lean#L61-L83
[cpuse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Separation.lean#L40-L62
[cpfinish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Main.lean#L42-L54
[circuit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/intro.tex#L28-L30
[wire]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/RealCircuits.lean#L42-L56
[game]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Main.lean#L108-L125
[sizes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L110-L149
