# Note 154 · Can every variable be required to appear?

**Yes. Corollary 7.2 still gives an exponential lower bound for Max-3SAT and Max-3XOR when every variable has to occur, even if no two constraints may use the same three variables.** This also preserves the Max-3SAT ratio consequence. We found no error in the stated corollary. The restriction matters to its proof because all the instances in the original rank argument leave most variables unused.

## What is actually required

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/lifting.tex#L13-L20) and [formal bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Statements.lean#L117-L132) concern instances on a set of $N$ variables. The [formal simplicity condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Definitions.lean#L131-L145) prohibits even two different sign patterns on the same unordered triple. It requires a nonempty list and imposes no coverage test. In [the proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/MaxCSP.lean#L22-L35), a column chooses just one variable from each of $v$ disjoint tables of width $L$. At most $v$ variables occur, out of $N≥Lv$. Every such column would be excluded by a coverage requirement.

There is a separate question about [objectives for every list](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Definitions.lean#L147-L170). If a relaxation is given only on simple instances, keep those objectives. Extend to other nonempty lists by averaging singleton objectives and set the empty objective to zero. This agrees at every assignment point, which is all the definition requires on the extra lists. This extension alone does not work if singletons are excluded too. The argument below requires objectives only on the constructed instances. As in the paper, the feasible set and assignment points must be common to all of them.

## Recovering the same guarantee

Write $d=7$ for SAT and $d=4$ for XOR. Fix $0<ε≤1/16$ and an integer $R≥2/ε$. Apply the [hard pattern construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/MaxCSP.lean#L36-L58) with error $1/R$. For a fixed table width $L$ and all large $v$, it gives a simple instance $I$ on $v$ names with optimum at most $d/8+1/R$. The matrix with entries
$$
1-1/R-I(x_{1,t_1},\ldots,x_{v,t_v})
$$
has positive semidefinite rank at least $2^v/R$. Here $I(z)$ denotes the fraction satisfied. We may retain the fact that the number of constraints $m$ is at least $v$. The [sampling proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/MaxCSP/RandomInstances.lean#L67-L86) takes $m=Δv$ for a positive integer $Δ$. The [next step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/MaxCSP/RandomInstances.lean#L143-L168) keeps that list intact. This count follows from the chosen witnesses, beyond the existential statement of the hard pattern lemma.

Choose an even $B≥2$ with $B^2≥2RL$. Use $v=\lfloor(N-3)/(BL)\rfloor$ tables and replace each entry by $B$ copies. There are $r=N-BLv$ names left, with $3≤r≤BL+2$. Call them anchors.

* For a column $t$, keep the original choice of one entry per table. For each constraint add all $B^3$ ways of picking one copy of each chosen entry, retaining the signs. This gives $T=mB^3$ constraints. Equal unordered triples would have to project to the same original triple and select the same copy at each variable.
* Pair up the copies within **every** entry, including unselected ones. For each pair add a positive triple with the first anchor. For each anchor after the first two, add a positive triple with the first two. These $D=BLv/2+r-2$ extra constraints cover all names. Their different numbers of anchors separate the three kinds of triples. Within each kind the supports are distinct.

**Arbitrary assignments.** Independently choose one copy of the selected entry for each variable of $I$. The expected fraction satisfied is exactly the fraction satisfied among the $T$ constraints, since the three variables of each constraint are distinct. Hence this fraction is at most $d/8+1/R$. For $v≥4$,
$$
RD ≤ 2RBLv ≤ B^3v ≤ T.
$$
Even if every extra constraint passes, the total fraction is at most $d/8+2/R≤d/8+ε$. This works at the endpoint $ε=1/16$ as well.

**Assignment points used for the matrix.** For each row $x$, give every copy its table bit and set all anchors to true. This assignment is independent of $t$. A pair of identical bits followed by true passes both predicates. So do three true bits. All extra constraints pass. If $w_t$ is the relaxation objective for this instance, use the affine function
$$
g_t(Y)=\frac{(T+D)w_t(Y)-D}{T}.
$$
At the assignment points this recovers the original $I(x_{1,t_1},\ldots,x_{v,t_v})$ exactly. Throughout the feasible set, $w_t≤1-ε$ gives $g_t≤1-ε(1+D/T)≤1-1/R$. Thus $1-1/R-g_t$ is nonnegative on that set. Applying the [same factorization step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/MaxCSP.lean#L28-L34) to these functions and points bounds the matrix rank in the positive semidefinite sense by the relaxation size plus one. The size is at least $2^v/R-1$, exponential in $N$ since $B,L,R$ are fixed. The [conversion from a ratio](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/MaxCSP.lean#L86-L100) compares the two guarantees on the same instances and goes through unchanged.

## Reproduction and scope

Run `sh audit-dec27/support154/replay.sh` from the audit root with Lean 4.34.1 and Python 3.10 or newer.

[Checks.lean](Checks.lean) proves the counting argument for arbitrary finite lists of triples, allowing any signed Boolean truth table on three distinct variables. It uses the unnormalized satisfied counts of [the source definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/MaxCSP/Instances.lean#L19-L39). The [ten reports](expected.log) cover resampling, the score bound, agreement on row assignments, support projection, the filler truth table, dimensions and slack. [finite.py](finite.py) also enumerates [128 layouts](finite.log) with four original variables and two copies per entry. Those small examples check the identities and coverage, outside the asymptotic parameter regime.

The Lean checks use a standalone finite model. The link to the original hard instances, the classification of the extra triples and the affine rank argument above are written proofs. The replay does not rebuild the original semidefinite lower bound.
