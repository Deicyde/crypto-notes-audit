# Note 216 · Can all edge probabilities be right and the balance estimate fail?

**Yes, even on a connected cubic multigraph at the stated size.** Keeping the complete two-color distribution at the ends of every edge allows a coloring that is monochromatic with probability at least 91.988%. Under the actual transfer this probability is vanishingly small on the same graph. The distinction is [Lemma 6.2(c)][lemma], which limits how far each vertex reads. Both the [formal statement][formal] and [proof][transfer] retain it. [Theorem 1.1][main] survives.

## Matching the actual edge laws

Take an even $N$ at least [the formal threshold][size]. Start with the path $0,1,\ldots,N-1$. Add a loop at each end and double each link $(i,i+1)$ for odd $i$. Every vertex has three [incident half-edges][graph]. The first half of the path already gives a bisection cutting at most two edges.

Let $p$ be the transferred red probability at every vertex, $q_i$ the probability of a color change across link $i$ and $Q=\max_i q_i$. Parallel edges have the same event. Loops never cross. By [Proposition 7.1][good] and transfer, $|p-1/2|\le0.00001$ and $Q\le0.08012$. Whatever the exact values, construct another law as follows.

* Give the all-red coloring probability $p-Q/2$ and the all-blue coloring probability $1-p-Q/2$.
* On the remaining mass $Q$, start with a fair color independent of a single uniform $T$ in $(0,Q)$. Change color along link $i$ exactly when $T<q_i$. Skip this step if $Q=0$.

Each vertex still has red probability $p$. Each link has probabilities $q_i/2$ in each of the two crossing directions. This determines its full table, since the two marginals agree. The monochromatic mass is exactly $1-Q$, the largest possible because a link attaining $Q$ must change color that often. Thus the mean absolute difference between the red count and $N/2$ is at least $0.45994N$.

In the real transfer, [the balance estimate][estimate] bounds that expectation by $(0.00001+2^{-115})N$. In fact, sample every $2R+1=524771$ vertices starting at zero. The $M=\lceil N/(2R+1)\rceil>2^{524980}$ sampled colors read disjoint sets of independent uniforms. Hence the actual monochromatic probability is at most $p^M+(1-p)^M<2^{1-M/2}$. This comparison uses the actual edge laws symbolically, without estimating any individual $q_i$.

## Checking locality without global covering maps

The paper uses [automorphisms of the covering tree][cover]. Here is a finite alternative.

1. At each vertex form a rooted tree of paths of at most $R$ steps. A step chooses a half-edge and arrives at its mate. Forbid only immediate reversal through that mate. Even at a loop there are three first choices and two continuations. Different paths stay distinct. Their endpoints give exactly the ball in the underlying simple graph. Projecting a path cannot increase distance, and every shortest simple path can be followed by choosing an edge on each link.
2. Give each path a Gaussian at its tip and one on each of the three outgoing arcs, including arcs leaving the boundary. Assign all four to the base vertex at the tip. This supplies precisely the [sites read by the rule][sites]. Every identification of this rooted ball with the cubic tree ball, including boundary arcs, extends to an automorphism between the two copies by continuing into the unused branches. Thus the choice of names has no effect.
3. Perform [the trades][trades] in one common order of base vertices with one shared uniform per vertex. Each rooted calculation only reads uniforms for its own ball. To compare the two ends of a given edge, join two depth-$R$ binary trees by that edge, with the central incidence reserved at each root. This gives the union of their two radius-$R$ balls on the cubic tree. Even for a loop the two central tips are distinct in this calculation. Use a single Gaussian per site in the union. Extra sites ignored by one rule integrate out, so its final function of the uniforms is unchanged. Each trade preserves red probability and contracts disagreement by $|\mathbb E(f-g)|\le\mathbb E|f-g|$ with the other inputs fixed. This proves the edge bound for those same vertex functions simultaneously. For a loop they are the very same function.

[Lean lifts by half-edges][ports] before [passing to simple distances][dist]. It [compares lifts][lifts] and sums over edge identities with multiplicity, then uses disjoint balls to obtain [independence and balance][proof]. Neither connectedness nor independence of the parallel edge indicators is needed.

## Checks

[Python](loops.py) compares the rotated port construction with paths of half-edges through radius four on all 4,769 labeled cubic edge multisets of orders two, four and six. It checks distance balls and 85,536 ordered edge views, including loops. It also verifies 7,074 full edge tables for 819 rational test laws and the large-order inequalities. These small probability tables test the construction, without purporting to evaluate the Section 7 rule. See [output](loops.log). The arguments for arbitrary size and radius are by hand.

[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L14-L21
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L23-L30
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L43-L66
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L78-L102
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/intro.tex#L12-L14
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L9-L13
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L4-L6
[good]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L72-L78
[estimate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Balance.lean#L67-L79
[cover]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L35-L39
[sites]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Definitions.lean#L46-L72
[trades]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/transfer.tex#L24-L33
[ports]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Cover.lean#L36-L63
[dist]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer/Cover.lean#L77-L118
[lifts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Transfer.lean#L28-L34
