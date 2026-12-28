# Note 177 · Can the disputed line matter in a short proof?

**Yes.** The [previous example](Rows.md) ended with an exponentially long assignment tree. On the same standard formulas we can finish the semantic proof in **linear length** with $O(k)$-bit numbers. Deleting any one of the filters, the disputed line $G$, or its immediate consequence $J$ invalidates the remaining list even if every inference may choose new premises. The surviving rows at $G$ differ exactly as before.

This tests the relevance of [finding 57](../../finding-57/README.md) to the [actual theorem][theorem]. The large coefficients occur **after** the disputed deletion. The construction respects the two-premise [semantic rule][rule]. The necessity claim concerns deletion from this particular list. A different proof can omit the lines. The completion uses semantic inference.

## Three assignments for the whole formula

Keep the semantic prefix of [Rows.md](Rows.md) through $J$. Write every line with right side zero, and identify it with the expression on the left of $\le 0$. Put

$$
A_i=P_i-Q_i,\qquad D_j=A_0+A_1-F_j,\qquad
G=A_0+A_1-F,\qquad J=G+A_2.
$$

Here $A_i$ are the first three input clauses, $D_j$ are the filters, $F_j$ their penalties and $F$ the control and suffix penalty. The prefix uses only unit coefficients. For each $i=0,1,2$ choose an incoming row with root copy $i$, root potential at least three, positive control potentials, $F=0$ and an allowed active triple. Use the same choices for root 2 even though the filters do not restrict it.

In the [column][game], give every true copy potential $q=p+M$ and every other copy zero. Choose bit position $k<n$ on the last layer. The other successor choices are arbitrary. The resulting [assignment][map] violates **only** $A_i$ among all input clauses.

* At the chosen start, the two encoded words $2M-p$ and $M-p$ differ only in bit $k$. At other starts the row word is zero. All three $Q$ bits vanish.
* On each true move the column word either equals the row word, since the offsets cancel, or has every bit set. False moves and false finishes have row word zero.
* At a true finish the column word is $3M-1$, whose ones cover every one of the row word $2M+p$. The [gate and output clauses][run] hold because the row wins and the column loses, as used in [the axiom proof][leaf].

Call these assignments $a_i$. Each satisfies all filters and has $J=1$. Only $a_2$ satisfies $G$.

## Making every filter necessary

Let $U$ be one more than the largest number of bits in a filter penalty. After $J$, infer one line per filter by addition with a positive multiplier,

$$
H_j=U J + D_j \le 0.
$$

All three $a_i$ violate every $H_j$. They show that $G$ is necessary for inferring $J$ at its position. Without $G$, any two earlier lines hold together on at least one of the three assignments.

Each filter $D_j$ has two private Boolean witnesses. Take root 0 or 1 and the [private active triple](Rows.md) for that filter. Set all three $Q$ bits to zero. Change one suffix penalty bit so that $F=1$. Such a bit exists and is used by no filter. These assignments need only be Boolean. They satisfy $G=J=0$, $D_j=1$ and every other filter inequality. They thus satisfy every other $H$ inequality. Among earlier lines apart from $D_j$, the only pair excluding both private witnesses is $A_0,A_1$. But $a_2$ satisfies that pair and violates $H_j$. So deleting $D_j$ blocks $H_j$.

Without $J$ the three $a_i$ leave only $G,A_2$ as possible premises of the **first** $H$ line. A private witness satisfies both and violates that line. None of these wide conclusions is a clause or variable axiom.

Sum the $H_j$ by binary additions into $S\le 0$. First partition the filters into two nonempty groups by the first active copy they specify, then sum within each group before combining the two totals. Both groups exist because many copy triples are entirely forbidden.

## A short derivation of the opposite inequality

We derive $K$, meaning $S\ge 1$. Choose the unused variable $z=$ `(false, none, .selector, 0)` in the [variable type][vars]. Selectors occur only at gates. The [game assignment][run] always sets this variable to zero.

Take the [short ordinary proof][short], interpreted semantically. Substitute zero for $z$ throughout and truncate at its first individually unsatisfiable line. Every preceding line has a Boolean model independent of $z$. Axioms mentioning $z$ simplify to tautologies. In each of two copies, replace every line $E\le0$ before that last step by

$$
E\le B b,\qquad b=z\text{ in one copy and } b=1-z\text{ in the other}.
$$

Take $B=2^{10k}$ for sufficiently large $w$. It exceeds the largest positive violation of any original line and of $K$. Present the actual clause or variable axioms as needed and weaken them by the semantic rule, repeating a premise if necessary. A tautology follows from a repeated $A_0$. Every copied step is valid because when $b=0$ it is the old inference, and when $b=1$ its conclusion is automatic.

At the truncated step infer $1-S\le B b$ directly. When $b=0$ the two premises have no common model. From the two copies of this last line infer $K$. Finish from $S\le0$ and $K$.

## Can another pair end the proof?

**Only $S\le0$ and $K$ are disjoint.** The following checks cover every pair, including repeated premises.

* The prefix, the $H$ lines and all sums hold at the all-zero assignment. Any one additional axiom is compatible with all these lines. Set all $P$ bits to zero and all $Q$ bits to one, then satisfy any one literal of the axiom, changing at most one bit. Any two axioms hold together on some $a_i$.
* Every $a_i$ satisfies $K$, so each axiom is compatible with $K$. For any proper partial sum or single $H$ line, choose a first active copy from the opposite group. Set $P_0=1$, all other start bits zero, one suffix penalty bit to one and just one active high bit to one, on the move from root 0 to this chosen first copy. Leave the other bits zero. Then $G=J=0$. Exactly the filters specifying this first copy have $D_j=1$, and all others have $D_j=0$. Thus $S>0$ while the chosen partial sum vanishes. The same choice works against an individual filter. It also satisfies $G$ and $J$.
* A guarded line is compatible with any individually satisfiable unguarded line by switching its guard on. Two guards of the same kind can both be switched on. With opposite guards, choose a model of one unguarded expression and switch on the other guard. This works also for the final guarded copies of $K$.

Thus a proof of this fixed list must use the sum at its last step. In particular a new choice of premises cannot bypass the final sum.

## Size and impact on the lower bound

For $m$ clauses, [the standard parameters][standard] give $L=40wnk<40wn^2$. By [the input count][count], $m\ge wn^2L^2(k+2)$, so there are at most $(3k+1)L^3\le120m$ filters. Each costs one line in the prefix, one $H$ and at most one addition. Each guarded copy needs at most twice the [original length][size] of at most $10500m$ lines. Hence the complete proof has at most $42360m+10$ lines, [below the game cutoff][cut] eventually.

There are at most $180m$ variables and the original numbers are below $2^{4k+21}$ by the [word bound][word] and [short proof][short]. Since $m$ is polynomial in $w$, the chosen $B$ suffices. All coefficients through the sum are polynomial in $m$. In the guarded copies the coefficient of $z$ is large, but $z$ is constant on game assignments, so it cannot add row values. The [map from refutations][map] and the [game theorem][many] force a line with more than $R$ row scores. It can only come from the original proof in the guarded part, since $R\ge 2^{k/2}$ [eventually][range] and every other line has polynomially many scores by the [integer range estimate][scores]. Thus the dispute reaches an indispensable line of a short proof without evading the lower bound for small coefficients.

Run `python3 -I -B forced.py` and compare the [transcript](forced.log). The [script](forced.py) checks the bit identities, all premise pairs on a small four-filter Boolean model, the guard argument for every two-bit threshold predicate and conservative size bounds at $w=256$. The general proof above uses the full family. The finite model checks only the local steps.

[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Statements.lean#L13-L24
[rule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CuttingPlanes.lean#L25-L50
[game]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L75-L115
[map]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/SmallCoefficients.lean#L16-L59
[run]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Formula/Solutions.lean#L63-L119
[leaf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/SmallCoefficients.lean#L36-L49
[vars]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Formula.lean#L52-L102
[short]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/ShortRefutation.lean#L68-L79
[standard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L149-L153
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Formula.lean#L33-L69
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Separation.lean#L40-L53
[cut]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L108-L137
[word]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Formula.lean#L48-L59
[many]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L105-L123
[range]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L75-L86
[scores]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/SmallCoefficients.lean#L61-L76
