# Note 166 · Can taking powers later repair an incorrect permutation lift?

**No. The proof takes the required power early enough.** We built a nine-lane liveness recognizer where using the same word for a swap and its inverse costs **1,089 dimensions in the first step** of the [sixteen-step chain][chain]. The budget for all sixteen is 1,024. This failure persists after making every stage idempotent. With the inverse chosen by [Lemma 4.3][conj], the first step costs 64 and all sixteen together cost 225.

## A machine where the distinction matters

Use the [four letters][letters] on nine lanes. A right-moving machine starts with all lanes present, takes the Boolean image of the current subset at each letter and accepts exactly the nonempty subsets at the right marker. Give the empty subset 2,051 copies numbered 0 through 2,050. On first reaching it, enter copy 0. On those copies the swap $S$ adds one cyclically, the break $D$ sends $i$ to $\min(i,1025)$, and the rotation and edge addition $A$ act trivially. The copies are deliberately redundant. All 2,562 states are reachable by breaking selected lanes and then, for the empty subset, repeating the swap.

For a nonempty word $w$ with last letter $L$, write $T_w$ for the state transition. By the [cut equations][cuts], the pairs in its relation are exactly

$$
((u,v\circ T_w),(v\circ T_L,v))
$$

for arbitrary bit labelings $u,v$ of the states. Indeed, each cell pulls the following labeling back along its transition. Thus the last labeling determines all the preceding ones except $u$.

Take $e$ to be the relation of $S^{4102}$. Its transition is the identity. It is idempotent, with fixed space consisting of $(v\circ T_S,v)$ for all $v$. This space is minimal among idempotent lifts of the identity. A word inducing the identity on lane subsets can only use permutation letters, since the other two maps on subsets are noninjective. Its state transition is then a permutation, and idempotence of the relation forces $T_w^2=T_w$ by the displayed formula. Thus $T_w$ is the identity and the fixed space has dimension 2,562. The empty word fixes the whole cut space.

Place $e$ on both sides of each word below. This preserves the state transition and ensures that the last letter is $S$. Now [loss at $e$][loss] is the rank of the equations $v(x)=v(T_w x)$. Equivalently, the fixed dimension is the number of cycles in the state map, since each connected component of a finite functional graph has one cycle.

* $A$ adds the edge $1\to2$. It changes exactly the 128 subsets containing 1 and missing 2, each to a fixed point. Thus $c=128$.
* $SAS$ adds $2\to1$ but advances the empty copies by two, merging all their cycles. The loss is $128+2050=2178$.
* The paper takes the swap lift $g$ and inverse candidate $y=g$, then replaces $y$ by $(yg)^{2050}y$. This works because $(yg)^{2051}=e$. The resulting word $S^{4101}AS$ has the same lane action as $SAS$ and loss 128. [Lean][leanconj] uses the exponent $m+1$ for the idempotent and $m$ for the prefix, so the same construction applies.

## The effect after taking the stage powers

Use hub 1, sources 2 through 5 and targets 6 through 9, with pairs in row order. The [eight-edge argument][eight] allows $8c=1024$. The initial break fixes 255 nonempty subsets missing lane 1 and 1,026 empty copies. At the first stage, the detour $2\to1\to6$ between breaks adds $2\to6$ on those subsets, removing 64 fixed points. The corrected lifts preserve the 1,026 copies. With just the first edge replaced by $SAS$, the map on those copies becomes $i\mapsto\min(i+2,1025)$. Every sufficiently high power leaves only one fixed copy. Thus the stage loses $64+1025=1089$.

At the end, a nonempty fixed subset missing the hub must either avoid all sources or contain all targets. This gives $15+15=30$ choices by splitting on whether any source occurs. The corrected chain loses $255-30=225$ dimensions, the other $225+1025=1250$. The failure concerns a shortcut. Both [the doubling step][double] and [the improved bound][better] obtain the cheap lifts before constructing the detours, as needed for [the main theorem][main].

## A separate proof that suitable lifts exist

Start with a minimal-fixed-space identity lift $e$ as in the paper. In the finite monoid $eSe$ of the [cover][cover], choose an idempotent identity lift $f$ minimal under the order $r\le s$ meaning $rs=sr=r$ on idempotents. Here $S$ denotes the cover semigroup. The [sandwich inclusion][sandwich] gives $\operatorname{Fix}(f)\subseteq\operatorname{Fix}(e)$, hence equality. In $fSf$ every lift $g$ of a lane permutation is a unit. A positive idempotent power of $g$ lifts an idempotent permutation, hence the identity, and is below $f$, so it equals $f$.

Put $F=\operatorname{Fix}(f)$. On $F$, the relation $f$ is equality modulo $N=\{v\in F:(0,v)\in f\}$ by subtracting diagonal pairs. Each $x=fxf$ gives a relation on $F/N$ by restricting to $F$ and taking classes. Membership is independent of representatives because $fx=xf=x$. This operation preserves products since any intermediate vector between two such factors lies between two copies of $f$ and [is fixed by it][between]. Moreover $f$ induces the identity and the fixed classes of $x$ are precisely the classes of its fixed vectors in $F$.

An invertible relation on the quotient is the graph of a bijection, linear here. Conjugation by it preserves the dimension of every fixed space on the quotient. Consequently $g^{-1}(faf)g$ has exactly the loss of $faf$ at $f$. This is at most the loss of $a$ at $e$ because every common fixed vector of $f$ and $a$ is fixed by $faf$. Taking $g$ to be any permutation lift sandwiched by $f$ proves the claim. This proof uses a smaller local monoid in place of the [formal argument counting round trips][trips].

Run `python3 -I -B fixed.py | diff -u fixed.log -` for the [checker](fixed.py) and [output](fixed.log). It checks all state transitions and reachability, all 72 corrected edges, the joint ranks, both chains of fixed spaces and the lane actions at every stage. The general argument is written mathematics. The checker uses exact binary elimination and does not compile Lean.

[chain]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/doubling.tex#L70-L92
[conj]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/fixed.tex#L43-L65
[letters]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/intro.tex#L23-L28
[cuts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/relations.tex#L33-L47
[loss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/fixed.tex#L9-L16
[leanconj]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Cover.lean#L65-L100
[eight]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/doubling.tex#L54-L67
[double]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Doubling.lean#L232-L281
[better]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/BetterExponent.lean#L44-L48
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Main.lean#L25-L43
[cover]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/relations.tex#L65-L77
[sandwich]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/LinearRelation.lean#L89-L92
[between]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/LinearRelation.lean#L83-L87
[trips]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/LinearRelation.lean#L119-L129
