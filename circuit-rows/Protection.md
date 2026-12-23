# Construction of the wire and survival through its entire prefix

This proves the [generated-wire result](Generated.md). All sizes called polynomial are in $w$ for [the standard parameters](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L138-L153). Write $m$ for the input-bit count and $e=n+wn^2$ for the number of directed vertex pairs between consecutive layers. The [upstream estimates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L48-L104) give admissibility, $R\ge2$ and polynomial $m$ for all sufficiently large $w$. The number $M=2^k$ grows faster than every polynomial.

Use all input bits, in any order, then both constants, then binary AND and OR gates. This is the [Boolean transfer's order](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/RealCircuits/Basic.lean#L80-L109), with AND and OR realized by minimum and maximum. The two constants here are constant nondecreasing gates fed an existing input twice. The [real-circuit definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Definitions.lean#L22-L42) counts these wires including inputs. We describe them in evaluation order.

## 1. Computing arbitrary predicates on the encoded rows

Choose a polynomial-size family of complete vertex paths, one through each consecutive vertex pair, so every weight occurs on at least one path. A path sum adds the **encoded**, nonnegative start words for all copies, the move words for all copy pairs at each prescribed step, and the finish words for all copies at its last vertex.

* On an [encoded row](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L92-L106) just one word per step is positive, and the path sum telescopes to $2M(w+3)$. The positive words give the true copies. Through layer $i$, before the finish, the partial sum is $2M(i+1)-p_v$, recovering the potential at that vertex.
* On any [winning input](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L68-L88), Min can follow the specified vertex sequence. The words chosen by a winning reply sum to at least $2M(w+3)$ because the decoded total is nonnegative. All other words are nonnegative.

Thus the sum $D_*$ of these path sums is a positive integer linear combination of **all** input bits. It equals a fixed $\tau$ on rows and is at least $\tau$ on every winner. On the layer $D_*=\tau$, the complement of a bit $z$ of coefficient $c$ is exactly the monotone test $D_*-cz\ge\tau$.

These tests have polynomial AND/OR circuits. Choose $b$ with $2^b$ above $\tau$ and every coefficient, add the constant $2^b-\tau$ to the retained terms and check for a carry out of position $b-1$. At each binary place feed the contributing bits, the constant bit and the previous carry in unary into a counting circuit. For inputs $z_1,\ldots,z_l$, the threshold for at least $j$ of the first $i$ follows from
$$
C_{i,j}=C_{i-1,j}\vee (z_i\wedge C_{i-1,j-1}).
$$
Use the usual constant boundary cases. Thresholds $2j$ give the next unary carry. The carry never exceeds $m+1$, and all coefficients have polynomial bit length. This construction works even if $c$ is a sum of powers of two.

By computing both polarities of each Boolean gate via De Morgan's laws, any polynomial-size ordinary Boolean predicate has a polynomial-size monotone implementation agreeing on that layer. In particular one can recover every row, check the encoding by re-encoding it, and test membership in a polynomial-time recognizable row family. The monotone implementation may do anything off the layer. We next ensure that even its **intermediate** gates preserve the desired rows during pruning.

## 2. The initial wires

For every raw bit $z$ form $B\wedge z$, with $B$ as in the [main report](Generated.md). Choose vertices $u$ in layer one and $v,v'$ distinct in layer two. Split the copies into equal halves. On rows let $G_0$ mean the true copies of $u,v$ are in the same half and $G_1$ mean opposite halves. For each class OR the masked bits at positions $k,k+1$ of the move words $u\to v$ over its copy pairs. Only the true pair can contribute on a row, and its encoded value is in $[M+1,3M-1]$, so these signals are $B\wedge G_i$ there.

For each source copy $j=0,1$ at $u$, OR the masked top bits of the moves to copy zero of $v$ and of $v'$. AND the two results. This signal vanishes on rows because only one source copy is true. It equals $B$ on columns because for each source at least one destination is not its successor, giving the [maximum encoded word](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L108-L115). OR this signal into both class signals. The resulting wires $H_i$ satisfy

$$
H_i=B\wedge G_i\text{ on rows},\qquad H_i=B\text{ on columns},\qquad H_i\le B\text{ everywhere}.
$$

The initialization through these wires has at most $P=4m+N+e+32$ wires. Every one depends on labels at at most four vertices on rows. Each uses only bits at positions at least $a$, or one lower bit possibly masked by $B$, where $A=2^a$ is the smallest power of two at least $128P^2$. Eventually $A\mid M/16$ and $(P+1)A<M/8$.

### Survival through initialization

For $1\le j\le P$ let $E_j$ require every potential to be at least $(j+1)A$ and every potential and every consecutive-vertex difference to have residue modulo $A$ in $[j+1,A-1-j]$. Take $E_0$ to be all rows. After initial wire $j$ all of $E_j$ survives under **both** deletion rules.

Inductively pin the at most four relevant vertices of any row in $E_j$. For a wire using only high bits, lower any subset of the pins by one. No relevant nonzero word crosses a multiple of $A$ since it changes by at most one and has residue away from the ends. Inactive words remain zero. For a wire using a low bit, lower by $A$ instead, preserving that bit. The mask $B$ is unchanged because the root potential stays positive. In either case every condition internal to the pins still holds at the previous margin, and the wire's value is preserved.

Uniformly complete the new pins subject to $E_{j-1}$. Before conditioning, any residue restriction still involving a free vertex fails with probability at most $(2P+1)/A$, since its residue is uniform. The same argument at the final margin works with only a valid root label fixed. In each case the excluded fraction is at most
$$
\delta=(2P+1)P/A+N(P+1)A/M<1/8
$$
eventually, by a union bound. Hence the conditional probability of $l\ge1$ prescribed free labels is at most $2/(LM)^l\le r^{-l}$. This uniform subset consists of previously surviving rows at the required score. It proves the induction, including the empty shift. Write $E=E_P$, a subset of the surviving rows even if initialization used fewer than $P$ wires.

## 3. Placing the target inside the surviving rows

Take the controls and six active positions in [the main report](Generated.md). All control potentials, even for $0\le h<2U$, exceed $M/4$ and have residue $A/2$. No two controls are adjacent.

Fill suffix positions in a fixed order, then the six active positions. For each position allow labels with potential at least $M/8$ and residue at cyclic distance **greater than** $P$ from zero and from the residues of all previously filled neighbors. At least a fraction
$$
7/8-(N+1)(2P+1)/A>5/8+1/(LM)
$$
of the labels remain. Take the first $r$ in lexicographic order for each suffix position and the first $s+1$ for each active position, using the latter as the digit list. The active positions are pairwise nonadjacent. Given the suffix their lists are fixed. The controls have constant residues, so the same choices work for every control tuple. Every resulting word lies in $E$.

All these tests cost polynomial time on binary labels. Count allowed residues by looping over the polynomial number $A$ of possibilities. Complete periods give counts by multiplication, with one partial period for the final cutoff. This gives the rank in a list without enumerating $M$ potentials. For the zero-free class of the six-position example, each sum residue contains $s^5$ words. Within a class the first five digits determine the sixth and their base-$s$ rank gives the lexicographic index. Hence membership in $T$ is polynomial-time recognizable.

## 4. Protecting every remaining wire until the final AND

Use part 1 to obtain a polynomial monotone circuit $F$ for membership in $T$ on rows. In copy $i=0,1$, replace each input $z$ by $(B\wedge z)\vee H_i$, and the constants zero and one by $H_i$ and $B$ respectively. Every new wire lies between $H_i$ and $B$ by induction. Each output on rows is $B\wedge(F\vee G_i)$. Their AND is the desired wire $g$, equal to the indicator of $T$ on rows and to $B$ on columns.

Count the new wires in the two copies together, excluding $g$. After $j$ such wires, all rows in $E$ with root copy zero and potential $p_*-hA$ for $0\le h<2U-j$ survive. This holds initially by part 2. At a wire of copy $i$, pin only the root. For the two shifts use indices $h$ and $h+1$, both available at the previous step. In each root fiber, sample uniformly from $E\cap G_i$. These rows have wire value one, so suffice regardless of the tested score.

In that fiber $G_i$ has probability $1/2$, even after one further label is specified, since one of its two independent copy halves remains free. The sample set has density at least $1/2-\delta$. A single label therefore costs at most $1/[2LM(1/2-\delta)]\le1/r$. For $l\ge2$ labels the bound $1/[(LM)^l(1/2-\delta)]\le r^{-l}$ suffices. This proves survival for both rules. There are polynomially many wires and $U$ grows faster than any polynomial, so every member of $T$ reaches $g$.

## 5. Completing the circuit without making the wire dispensable

Using part 1 again, compute a monotone $h$ agreeing with the complement of membership in the **encoded** set $T$ on $D_*=\tau$. OR in the test $D_*>\tau$. Then $h=0$ throughout $T$ and $h=1$ on every winner outside $T$.

In any circuit for WIN, replace every use of the raw bit $B$ by
$$
Q=g\vee(B\wedge h).
$$
The prefix and $h$ still read the original bits. We have $Q\le B$ and equality on all winners. Losing inputs remain losing by [monotonicity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Instances.lean#L34-L40). For each encoded $x\in T$, clearing $B$ makes $D_*<\tau$, hence loses. Forcing $g=0$ thus loses **every** $x\in T$, and forcing $g=1$ wrongly accepts **every** corresponding input with $B$ cleared.

An optimal monotone Boolean circuit incurs only polynomial additional size. Alternatively take [the upstream real circuit and its final comparison](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/RealCircuits.lean#L15-L19), giving a complete polynomial-size monotone real circuit after substitution. This latter length is eventually below $2^{w-3}$. The small score range is guaranteed only through the constructed Boolean prefix.

This is a written proof. Run `python3 -B generated.py` and compare [generated.log](generated.log) for finite tests of the six-position obstruction, path sums, monotone thresholds, guards, shifts, and parameter inequalities. The checks do not build the full asymptotic circuits or recompile Lean.
