# Note 166 · Can deleting the hub erase the very edge being counted?

**Yes if done too early.** Both [the paper][paper] and [Lean][step] first form the entire step. We found a second proof of the step that keeps both original linear relations, with exactly the same loss. We also proved that rearranging the edges of the rectangle cannot improve the exponential estimate obtained by deleting lanes.

## An actual failure of projection

Take a source $u$, a target $v$ and the hub $z$. Keep $u,v$ and discard $z$. Both $I+E_{uz}$ and $I+E_{zv}$ become identity matrices on the kept lanes. Their product restricts to $I+E_{uv}$. The two-step path through $z$ disappears if we project each factor separately. This happens at **every** [detour][detour] of the proof.

Let $P$ be the earlier source-to-target edges. The stage $Q$ consists of $P$ and all loops except the one at $z$. A product of any two stages takes the union of their edge sets. A path can use at most one off-diagonal edge because no target is a source. In

$$
Q(I+E_{uz})(I+E_{zv})Q
$$

neither half of the detour can survive alone. The first $Q$ has no entry into $z$ and the last has no exit from $z$. The complete detour gives exactly $u\to v$, because only $u$ enters $u$ and only $v$ is reachable from $v$ in $Q$. The new stage $Q'$ is idempotent, so taking a positive power to [make its lift idempotent][power] preserves its matrix. This does not require the individual detour factors to survive projection.

## A smaller cover with the original lifts

Choose a set $K$ of retained lanes containing $u,v$, omitting $z$ and omitting an endpoint of each earlier edge. Order the lanes in three groups.

1. All discarded lanes other than targets, including the hub.
2. The retained lanes $K$.
3. The discarded targets.

Both stages are block upper triangular in this order. Any path starting and ending in the middle group must stay there at every factor of a product of block upper triangular matrices. Once it enters the last group it cannot return. Thus these matrices form a semigroup, and projection to the middle block preserves products of any length.

In the [given cover][cover], take all relations whose matrices are block upper triangular and map them to the middle block. This is a homomorphism on a semigroup of relations. Projection preserves matrix inclusion, so the composite still reverses inclusion of relations. Every elementary matrix on $K$ extends by identity on the discarded lanes, and this extension is elementary on the full set. The same holds for products. Consequently the new cover has all the required lifts.

The **same** $q,q'$ lifting $Q,Q'$ now lift $I_K,I_K+E_{uv}$. Idempotence of $q$ is unchanged. The [loss][loss] depends only on the two relations on the original vector space, so it is unchanged as well. This proves the induction step directly, avoiding the [replacement lifts in Lemma 5.2][restriction]. That lemma covers more general matrices. See [the separate Lean derivation](Diagonal.md) for the version using extensions by zero.

No extra input symbols are needed. Swaps of adjacent lanes are conjugates of the named swap by powers of the rotation. These generate all permutations. Conjugating the named insertion and deletion gives every other insertion and deletion. Zero extension is obtained by breaking each discarded lane. Thus the [original four symbols][letters] supply [all the required matrices][words]. The restricted cover selects lifts by their **whole** matrix. A word representing such a lift may leave the triangular class at an intermediate letter. The argument recurses on covers, without reading these intermediate letters as separate steps or presuming that an arbitrary word for a matrix gives a particular lift.

## Can a different order save more lanes?

Consider any ordering of all edges of an $m$ by $n$ rectangle. Write $a,b$ for the numbers of sources and targets discarded at a given step, excluding the hub. Number both sides from zero. In [row order][rows] the step $(i,j)$ forces deletion of all earlier sources because each already points to $j$. All earlier targets must also go because $i$ already points to each of them. These deletions suffice. The same is true in order of increasing $i+j$ with arbitrary tie breaking. Every earlier edge has a smaller coordinate. Both orders realize $(a,b)=(i,j)$ at every step.

For **any** order and valid deletions, at most $pq$ steps have $a<p$ and $b<q$. To see this, assign each source a distinct rational number and do the same for the targets. At each qualifying step form the polynomial

$$
\prod_{s\text{ discarded source}}(X-s)
\prod_{t\text{ discarded target}}(Y-t).
$$

It vanishes at every earlier edge and is nonzero at the current one. Evaluation on the qualifying edges in order gives a triangular matrix with nonzero diagonal. The polynomials are independent and all lie in a space of dimension $pq$, with degrees below $p,q$ in the two variables respectively.

For $0<\lambda<1$, write $\lambda^a=(1-\lambda)\sum_{p>a}\lambda^{p-1}$, and similarly for $b$. The count above is at most $\min(p,m)\min(q,n)$, by capping $p,q$ at the side lengths. Both stated orders attain every cap simultaneously. Thus, including the obligatory deletion of $z$,

$$
\sum_{\text{steps}} \lambda^{1+a+b}
\le \lambda\,(1+\cdots+\lambda^{m-1})(1+\cdots+\lambda^{n-1}).
$$

This proves optimality for the [exponential comparison][better] on a fixed rectangle with this deletion rule. It gives no upper bound on what other proofs of [Theorem 1.1][theorem] can achieve.

## Reproduction

Run `python3 -I -B hub.py | diff -u hub.log -`. The [checker](hub.py) constructs four-symbol words for every transposition, insertion and deletion at widths nine and eleven. It checks all 524,288 combinations of a new edge and a predecessor set in the four-by-four construction, and all 25 steps in each of the two five-by-five orders. It also checks projection on ordered pairs of the row stages and extended generators for each step. A separate dynamic program over all subsets of the nine edges of a three-by-three rectangle maximizes the qualifying counts over all orders and valid deletions. The [log](hub.log) reports the nine sharp bounds. The polynomial argument for arbitrary rectangles is a written proof.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/doubling.tex#L70-L103
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Doubling.lean#L153-L178
[detour]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Doubling.lean#L74-L115
[power]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Doubling.lean#L191-L210
[cover]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/relations.tex#L61-L89
[loss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/fixed.tex#L7-L16
[restriction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Cover.lean#L109-L135
[letters]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Definitions.lean#L96-L110
[words]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Elementary.lean#L54-L87
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/BetterExponent.lean#L35-L70
[better]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/doubling.tex#L106-L111
[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/intro.tex#L23-L30
