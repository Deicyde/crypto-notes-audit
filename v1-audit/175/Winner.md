# Note 175 · The game algorithm can be forced to name the winner

**On an actual input of Theorem 1.1 the game algorithm must name Alice even though Alice wins.** For our refutation with $S=11n+9$ lines her smallest winning strategy has exactly $8\cdot 2^n+3n$ positions. Each formula is satisfiable before substitution, all axioms occur in the proof and the two shared bits have consistent values. The forced answer holds for all sufficiently large $n$.

This tests an essential qualification in [Theorems 1.1 and 1.2][intro]. The game algorithm names a player with no winning strategy of size at most $3S$. Only when a small winning strategy exists must the player named be the loser. The [formal reduction][reduce] needs just one direction of [Lemma 5.4][truth]. A solution supplies a small winning strategy. On our input both sides are unsatisfiable, so naming the winning player still gives a correct interpolant answer.

## A short refutation

Take $n\ge1$ and shared bits $x,u$ numbered 0 and 1. Alice's other variables are $v,y_i,a_{i,0},a_{i,1}$ and Bob's are $t,z_i$, for $0\le i<n$. Write a line by its **false set**. For example $x=0,y_i=1$ denotes the clause $x\lor\neg y_i$. Joining conditions means intersecting false sets. Under the [semantic rule][rule], a line follows from two others when their false sets together cover its false set.

Use this order, from the empty clause towards the axioms as in [Lean's list][search]. A or B beside a line puts it into that input CNF. All other lines are derived. Within each group enumerate the bits in increasing order.

1. Start with no conditions, then $x=0$, then $x=1$ (B). Continue with $x=0,u=1$ and its two refinements by $v=0,1$ (both A).
2. Write $E_i$ for $x=u=0$ together with $y_j+z_j=0$ modulo two for $j<i$. For each $i<n$ append the following five lines in order.
   * $E_i$.
   * Both $C_{i,b}=E_i\cap\{z_i=b\}$.
   * Both $F_{i,b}=C_{i,b}\cap\{y_i=1-b\}$.
3. Append $E_n$, then all the A clauses with false sets $x=0,y_i=1-b,a_{i,b}=c$ for $i<n$ and bits $b,c$.
4. Append $u=0,t=1$ (B). Write $T_i$ for $u=t=0$ and $z_j=1$ for $j<i$. For each $i<n$ append $T_i$, then its refinement by $z_i=0$ (B). Finish with $T_n$ (B).

The two $C$ lines cover $E_i$. The false sets $F_{i,b}$ and $E_{i+1}$ cover $C_{i,b}$. Splitting on $a_{i,b}$ gives the two A axioms covering $F_{i,b}$. The last part splits $E_n$ by $t$ and then tests successive $z_i$. The first six lines split by $x,u,v$. All premises have larger indices. In particular, A has a solution exactly when $x=1$ and B exactly when $x=0,u=1$. All four substitutions are legal.

## What questions does the formal game select?

[The search][search] tries the zero form and then every listed form in order, taking the first later line covering each half. This matters because a different proof search might skip the hard part. Here its questions are exactly the splits above. At $C_{i,b}$ the question is $y_i$.

To check priority, restrict each later false set to the current line. A nonempty half cut out by a nonconstant question can be contained only in a restriction of codimension zero or one. No later set contains the entire line. At $E_i$ for $i<n$ the only later hyperplanes are the two $z_i$ slices, the equality $y_i=z_i$ and the two $t$ slices. The form $z_i$ occurs first. At $C_{i,b}$ they are the two $y_i$ slices and the two $t$ slices. At $F_{i,b}$ they are the two $a_{i,b}$ slices and the two $t$ slices. In each case the first pair comes before $t$. At $E_n$ only the $t$ slices remain. The initial and final splits follow directly from the ordered list. All these tests precede substitution.

Now fix **$x=u=0$**. The [two shares of a parity][shares] are the two players' contributions to its value. With these [moves][search], the initial questions are forced. At $E_i$, Bob freely selects $z_i=b$. At $C_{i,b}$ Alice must answer $y_i=b$ to win. The alternative reaches $F_{i,b}$ where either answer to $a_{i,b}$ loses for Alice. Matching $b$ instead adds it to the recorded vector of common values for the equalities in $E_{i+1}$. The next pair of variables is fresh, so both next choices remain possible. Finally all branches from $E_n$ terminate in B axioms and win for Alice.

Hence every winning strategy includes every one of the $2^n$ positions at entry to $E_n$. To see the exact minimum, count the position before each question and those after Alice's permitted answers. There are four initial positions. For $i<n$ the $E_i$ and $C_{i,b}$ together cost $6\cdot2^i$. The $E_n$ question costs $2\cdot2^n$. The two $t$ branches forget the matching history and together add $3n+2$ positions. These positions are forced and taking just these suffices.

## Why the actual algorithm must give this answer

Take any one of the $2^n$ entries to $E_n$. Change just this node to a terminal where Bob wins. The resulting finite acyclic game has a [Bob strategy][game] of size $10n+5$. Follow the chosen vector, accepting either reply at each $C$. A mismatch goes to $F$, where Alice loses. Count four initial positions, two at $E_i$, three at the selected $C$, five for a mismatch including both A terminals, and one final terminal. This is less than $3S$.

Any deterministic algorithm meeting Theorem 1.2 that asks fewer than $2^n$ questions on the original game misses some such entry. Changing that entry leaves every oracle answer and hence the output unchanged. On the modified game it cannot name Bob. So on the original game **it must name Alice**. The modified game need only be a legal input of Theorem 1.2. The original game comes from the specified refutation.

Lean uses $s=3S$, [sets][levels] $d=\lfloor\log_2 s\rfloor+2$ and [asks][budget] exactly $(2^d+1)(d+2)2^{288d^3}$ questions before its [answer][answer]. This is below $2^n$ for all sufficiently large $n$. At $n=2^{24}$ the query count has 8,579,845 bits, fewer than $n$. The game algorithm's correctness is used [here][correct]. This argument rules out interpreting the output as the loser on arbitrary refutation games. The [paper's proof][paper] makes no such assumption.

## Reproduction

Run **python3 -B winner.py** and compare [the output](winner.log). The [program](winner.py) checks the first-question and first-premise searches by elimination, also by full enumeration for $n=1,2$. It plays all four substitutions at the listed sizes through ten, checks the forced strategy, and verifies the Bob strategy for every single change at the last matching stage. For the large example it checks the budget only.

With Lean 4.34.1 and the pinned Mathlib on the search path, run

    python3 -B replay_winner.py /path/to/crypto-notes | lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --stdin

[The extractor](replay_winner.py) reads the pinned game definitions and dialogue recursion, parameterizing the question function. [Lean](Winner.lean) checks game validity after cutting one node, invariance of the dialogue and the forced output given the strategy and query bounds. See [the axiom report](Cut.log). The family and strategy counts are by hand. No full upstream rebuild was performed.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/tex/intro.tex#L13-L25
[reduce]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Interpolation.lean#L42-L57
[truth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Refutations/Game.lean#L261-L289
[rule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/ParityResolution.lean#L16-L37
[search]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Refutations/Game.lean#L77-L106
[shares]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Refutations/Game.lean#L45-L61
[game]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Definitions.lean#L62-L78
[levels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/SmallStrategies.lean#L18-L21
[budget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Games/Exploring.lean#L21-L25
[answer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/SmallStrategies.lean#L53-L56
[correct]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Games/Exploring.lean#L238-L248
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/tex/reduction.tex#L64-L76
