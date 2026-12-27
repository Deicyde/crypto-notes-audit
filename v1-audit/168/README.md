# Note 168 · One extra bit changes the number of queries

**Finding 97.** The [Lean README][readme] discloses that the objective values differ. This can change the cost of **finding the sink itself**. On a family of 70 legal inputs in dimension 2,240, one query to the Lean objective finds the sink with certainty. With the paper's objective, even a quantum algorithm needs two queries for success probability $2/3$ under the uniform law on the same family.

**[Theorem 1.3][main] survives.** It requires the existence of a hard distribution. Our family is a restricted promise, and the proof controls the answers of both constructions. We also show a strict conditional difference under the original independent law. [Finding 79][prior] concerns the geometry of the cubes, a separate question.

## What a query reveals

Both [questions][definition] return an objective value and the outmap. In the [paper][paper], a completed block records a zero and its test records one for light, zero for heavy. A refused write ends with one. The final write has **no test**. The value encodes the complemented history with zero padding, followed by the outmap in coordinate order. A block is heavy if it has at least $h$ disagreements with the query.

[Lean][run] records one bit per completed write, true for heavy. A refusal ends the list. It [also tests the final write][finish]. Its [value][value] encodes the lexicographic position of the list and the outmap. The position uniquely identifies every possible list since the [script depth is below the dimension][depth]. The extra test can reveal whether the query has at least $h$ ones on a hidden set of coordinates.

## The same search problem with two different answers at a query

Use the [actual parameters][parameters] $P\ge2$, $L,h\ge1$, block size $b=16^Lh$ and $n=4Pb$. Start with $P$ disjoint pairs of blocks $(A_i,B_i)$, indexed cyclically, and $2P$ more blocks in reserve. Split $A_i=C_i\sqcup T_i$ with $|T_i|=h$. Mark $2h-1$ coordinates $Y_i$ in $C_i$, one coordinate $e_i$ in $B_i$, and a common set $Z$ of $h$ reserve coordinates. Identify bit strings with their sets of ones. Query

$$
v=\bigcup_j T_j.
$$

The hidden input is a pair $(i,d)$ with $d\in\{0,1\}$. The following choices specify the relevant phases of a [legal instance][construction]. The ordered blocks can be realized by [Lean’s permutations][permutation], which take the first block from the last group of positions. Fill all unmentioned data identically within each pair, with any legal completions.

1. Along the path of first-block passes, offer $A_{i+1},B_{i+1},A_{i+2},B_{i+2},\ldots,A_{i-1},B_{i-1}$ in order, each as the first block of its own phase. The strings agree with $v$. At $v$ these $2P-2$ blocks pass one at a time.
2. With $2P+2$ blocks left, the first block is $C_i\cup T_i$ for $d=0$ or $C_i\cup Z$ for $d=1$. The second is $B_i$. The string has ones exactly on $Y_i$.
3. If this phase passes at the **first** block, one further phase starts with $B_i$ and string $d$ at $e_i$, zero elsewhere. This branch is used by the sink.

At $v$ the first block in step 2 is heavy and the second is light. Exactly $2P$ blocks remain, so the [stopping rule][stop] writes zeros and halts. The outmap is $Y_i\cup T_i$, identifying $i$. The paper history is $(01)^{2P-2}00010$ for both variants. In Lean the last set contains zero query ones for $d=0$ and $h$ for $d=1$. The final test gives $d$ exactly.

The sink is

$$
s_{i,d}=(v\setminus T_i)\cup Y_i\cup\begin{cases}\varnothing&d=0,\\\{e_i\}&d=1.\end{cases}
$$

Indeed on this vertex every first block passes with no disagreement, and the final zero write matches the remaining bits. Its outmap is empty, which identifies the unique sink by [Proposition 4.3][uso]. Thus one Lean query suffices. With paper queries, first recover $i$ at $v$, then test $s_{i,0}$ for an empty outmap.

## Why no better single query suffices

For any query $w$ call $j$ bad if $w$ differs from $v$ at least $h$ times on $A_j$ or at least $h$ times on $B_j$. Let $D_i$ be the set where **only** $i$ is bad. The $D_i$ are disjoint. The two paper oracles for pair $i$ agree everywhere outside $D_i$.

* A bad earlier block diverts the run before step 2. A pass after the first block changes the [phase name][construction] permanently. A descent never returns. This holds also for Lean's [nested remainder names][finish], since a skipped remainder can never reappear.
* Otherwise, if $i$ is good, at least $(2h-1)-(h-1)=h$ coordinates in $Y_i$ still disagree. Both first blocks are heavy and both second blocks are light. The exchange of $T_i$ and $Z$ has no effect on the paper output because both sets receive zeros and the final write has no test.

Choose the $2P$ inputs uniformly. A classical query distinguishes at most one pair. Its success is at most $1/2+1/(2P)$. For a [quantum XOR query][oracle], let $w_i$ be the probability mass of its address in $D_i$ immediately before the call. Ancillas are arbitrary. The two output states $x_i,y_i$ for that pair have inner product with real part $r_i\ge1-2w_i$ since the oracles agree elsewhere and preserve each address. A common final unitary preserves this inner product.

Even granting the pair index afterward, let $d_i$ be the difference in probabilities of guessing variant zero on the two inputs. A binary test can only improve success over naming the full sink. For the corresponding projection $E$, the reflection $2E-I$ is an isometry and

$$
2d_i=\operatorname{Re}\langle x_i+y_i,(2E-I)(x_i-y_i)\rangle,
\qquad d_i^2+r_i^2\le1
$$

by Cauchy–Schwarz. Since $\sum_i w_i\le1$, one has $\sum_i r_i\ge P-2$. Summing the unit-disk bound and applying Cauchy–Schwarz to each coordinate gives

$$
(\textstyle\sum_i d_i)^2\le P^2-(P-2)^2=4(P-1).
$$

The optimal average success with one quantum call is therefore at most $1/2+\sqrt{P-1}/P$. This is below one for $P\ge3$ and below $2/3$ for $P\ge35$. At 35 the strict comparison is $36\cdot34=1224<1225=35^2$. The separation works for arbitrarily large parameters, including $P=16^L\ge256$.

### The bounds are attained

Query $u_j=s_{j,0}$. If $i=j$ the first $2P-2$ tests are light. Otherwise the first heavy test is number $2((j-i)\bmod P)-1$, at $A_j$. These tests are available since passing requires at least $2P$ top-level block tests before the cutoff, and an all-heavy descent tests all remaining blocks. Knowing $j$ identifies $i$. On the diagonal the outmap bit at $e_j$ equals $d$. Even at $h=1$, where this mismatch makes $B_i$ heavy, the next zero block is light and the marker remains written. Off the diagonal the entire response is independent of $d$. A fixed $j$ therefore attains the classical bound by guessing the missing bit on the other pairs.

For a quantum call use a uniform superposition of $j$. Copy the first $2P-2$ test bits from their fixed positions in the complemented paper history. Put the outmap answer bit at $e_j$ in the minus state to obtain its sign as a phase, and all unused answer bits in plus states. Reversibly recover $i$ from $j$ and the tests. Erase the copied bits using $i,j$, remove the known off-diagonal phases and uncompute the address. The two states of $j$ are now the uniform state and that state with the sign at $i$ reversed. Their overlap is $1-2/P$. For two equally likely pure states with overlap $c$, projecting onto the positive eigenspace of the difference of their density matrices gives success $(1+\sqrt{1-|c|^2})/2$, since its two nonzero eigenvalues are $\pm\sqrt{1-|c|^2}$. This attains the upper bound using the specified bit encoding.

## Does the independent instance law ever expose the difference?

Yes, even for the optimal guess of the **entire sink** after a fixed query. Set $P=L=h=1$, $n=64$ and query the string with ones at $j,k$. Condition on paper history $00010$ and target $A\cup\{j\}$ for five other positions $A$. The outmap and query determine the target. The first block is heavy, the second light and the final 32 positions $W$ receive zeros. All of $A$ must be in the first block. The likelihood of the prescribed labels on the two blocks is $2^{-32}$ for every allowed placement.

| Terminal test | $j$ in first block | $j$ in second block |
|---|---:|---:|
| Light, $k$ in first block | $11\cdot10$ | $11\cdot16$ |
| Heavy, $k$ in $W$ | $32\cdot11$ | $32\cdot16$ |

These weights count ordered placements after assigning $A$. The sink uses the first block and the first block of the independent child reached by a first-block pass, then zeros. This child uses a uniform 16-subset of the remaining 48 positions with uniform labels. The best guesses need only consider $A$ and $A\cup\{j\}$. Extra ones only require more positions in that subset and never increase likelihood. For row weights $u,v$ the best unnormalized mass in units of $2^{-16}$ is $\max(v,u+v/3)$. Pooling the rows gives $1037/1725$ in those units. With the terminal test one can optimize separately, giving $1048/1725$. This is a conditional gain on an event of positive probability. These small parameters give no nontrivial round lower bound.

## Why the main lower bound holds

The [formal theorem][statement] is about a distribution on completely unimodal functions. The example above does not beat the lower bound on the chosen hard distribution. More directly, [the proof][reveal] permits any fixed answer computed from the vertex, the Lean history and the outmap. The paper history can be reconstructed by following the public control flow. Each nonterminal completed write gives zero and the complemented test bit. A completed final write gives just zero. If the list ends before the script halts, the next write was refused, giving one. The remaining block counts and levels are determined by earlier bits. Adding heavy witnesses immediately has no effect before a descent, since the intervening writes are disjoint from them. This recovers the paper objective inside the same proof, including for quantum queries, without charging an extra oracle call. The reverse direction can cost an extra query on the displayed promise.

## Evidence and limits

* [Replay](check.py) · [Output](check.log). Run `python3 -B check.py /path/to/crypto-notes`. The script verifies the pinned [upstream evaluator][code] by SHA-256, runs both variants on the stated vertices and uses a separate evaluation of the relevant Lean branches. It checks the candidate queries for all ordered pairs of indices, samples additional queries outside the distinguishing regions and independently counts the conditional weights. The numerical threshold check uses exact rational arithmetic.
* [Standalone Lean check](Query.lean) · [Axioms](query.log). Run `lake env lean -j1 -DautoImplicit=false Query.lean` with Lean and Mathlib 4.34.1. It checks the aggregation and strict thresholds from the stated overlap, mass and measurement inequalities. The construction, disagreement regions, quantum argument and transfer above are written proofs. We did not rebuild the upstream Lean project.

[prior]: ../../note-168/README.md
[readme]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/README.md#L49-L55
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/intro.tex#L15-L40
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Definitions.lean#L59-L82
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L62-L72
[run]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Construction/Runs.lean#L177-L193
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Construction.lean#L78-L96
[value]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/UniqueSinks.lean#L165-L225
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds.lean#L20-L42
[parameters]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L5-L16
[construction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/construction.tex#L3-L27
[stop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/construction.tex#L43-L57
[uso]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/sinks.tex#L34-L42
[oracle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L11-L16
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Statements.lean#L77-L92
[reveal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds.lean#L44-L67
[code]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/code/cube.py#L47-L102
[permutation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Construction.lean#L48-L74
