# Note 177 · Can a few unrestricted lines absorb the discrepancy in #57?

[Finding 57 reaches a line used in an actual refutation](Rows.md). Could short proofs put all their large coefficients on a handful of lines and let the rest use small numbers? **No.** For the published family, a polynomial-length proof needs a connected set of at least $m^{3/10-o(1)}$ lines, each with many large coefficients on **both** halves of the variables. The paper [counts values at a single line and explicitly limits steps to two premises][intro]. We prove the stronger statement below to test how much that limitation and the choice of row distribution matter.

This is a written argument about the actual family. It preserves the main conclusions. The finite checks at the end test the new combinatorial step. No upstream theorem asserts this strengthening.

## Statement

Use the [published game][game] and [standard parameters][params]. Write $\ell=\lceil\log_2 w\rceil$, $k=8w\ell$, $M=2^k$, $n=k+1$, $N=1+(w+1)n$ and $L=320nw^2\ell$. Fix a polynomial budget $w^D$ for nodes, with $D\ge0$, and put
$$
h=\lceil D\rceil+4,\qquad
R_*=\frac{M}{h[w(2N+1)]^h},\qquad
B=\left\lceil\frac{(w-h)(n-2h)^2}{\lfloor h^2/4\rfloor}\right\rceil .
$$
All claims below hold for sufficiently large $w$ at fixed $D$. The [size estimates][size] give $m=w^{10+o(1)}$ for either clause count or input-bit count. Thus any polynomial budget in $m$ is covered by some fixed $D$.

Fix the actual premise occurrences in a [triangle derivation][dag] and start from any node covering all pairs. For $\Delta=\{(x,y):a(x)>b(y)\}$, count the distinct sets of columns seen by its rows. Call a nonleaf **large** if this count exceeds $R_*$. A leaf is always treated as small, even if someone has chosen a complicated subset of the bit rectangle as its triangle.

* Among the ancestors of the complete node, including that node, some small nonleaf has at least $B$ **distinct** first small premises when one follows all premise paths through large nodes and stops at the first small node on each path.
* Consequently a binary derivation has a connected set of at least $(B-2)/2=\Omega_D(wn^2)$ large nodes. Connectivity ignores the orientation of edges. This need not be one long path.
* Even if semantic steps may take many premises, any proof in which all nodes are small must have a step using at least $B$ different premises. This addresses a bounded part of the limitation in the introduction. It gives no lower bound against a step allowed to read every clause at once.

In particular, using the [line map][cp], **each** of those large lines has at least
$$
k-b-O_D(\log w)
$$
coefficients of magnitude at least $2^b$ **in each half**, simultaneously for every integer $0\le b\le k$. At the paper's threshold $2^{k/3}$ this forces at least $2k/3-O_D(\log w)$ such coefficients per half, rounding $b$ up. In the [real-circuit map][real], each large wire takes at least $2^{k-O_D(\log w)}$ distinct values on rows and at least that many on columns.

## Keep only the small nodes

Restrict to ancestors of the chosen complete node. It is small since its row sections are identical. For every small nonleaf take the set of first small premises just defined, called its frontier. The frontier covers the node by repeated application of the covering rule. If $r$ distinct large nodes were visited from a binary node, there were at most $2(r+1)$ outgoing premise edges to inspect. At least $r$ entered large nodes. Therefore the frontier has at most $r+2$ members, even with extensive reuse. Deleting the starting node leaves at most two connected components of large nodes since each is reached from one of its two premises. This proves the connectivity claim once we establish the frontier bound.

The distinct row sections form a finite chain under inclusion. Give them ranks starting at 1. For each column take its first rank of appearance minus one, or the largest rank if it never appears. Comparing row rank strictly against that number represents the identical triangle. Hence at each small nonleaf we may use at most $R_*$ row scores. We do not change any triangle or premise and do not need a bound at leaves.

Process **only** the small nonleaves in chronological order. Start with every row and column. The following deletions are from the incoming survivors at that node, with losses measured in the original uniform spaces.

1. Use at most $h$ remembered vertices, called pins. A nonempty set of rows agreeing on those labels is spread if a uniform row in it has probability at most $(w/(LM))^j$ of extending any given $j$ labels elsewhere. Attaining score $a(x)$ means having such a set of incoming rows with scores at least $a(x)$. In the [attainment argument][shift], maximize the density of exceptional rows conditional on pins times $w^{-|\text{pins}|}$. If their measure exceeds $w^{-h}$, the maximizer has fewer than $h$ pins. Comparing with further restrictions gives spread, and a minimum-score row of the conditional exceptional set contradicts exceptionality.
2. For every score, pin domain and nonempty subset of that domain, discard rows extending a lowest attaining partial row under common downward shifts of that subset. There is at most one lowest per shift class. Each class has a representative with a shifted coordinate at zero. So the additional loss is at most $R_*(2N+1)^h h/M=w^{-h}$. For every surviving row choose attaining pins that now permit a positive downward shift for any specified nonempty subset, still attaining the original score.
3. Put $\theta=[w(NL+1)]^{-h}$. By the [dense column argument][dense], for every surviving column and every restriction to at most $h$ entries, incoming columns agreeing with it there and of no larger score have conditional density greater than $\theta$. Indeed for a fixed restriction the largest failing score bounds the entire failing fraction by $\theta$. Summing over domains loses at most $(NL+1)^h\theta=w^{-h}$.

The first two steps use the same incoming rows. Total losses are at most $2w^{D-h}$ for rows and $w^{D-h}$ for columns. The uniform witnesses used here are also allowed under the more permissive convention in [#57](../../finding-57/README.md). We nowhere replace a weighted witness by a uniform sample of its support.

A state at a small node is a rectangle of incoming survivors inside its triangle, with rows spread over at most $h$ pins and columns of density greater than $\theta$ conditional on the corresponding pinned entries, agreeing there. The pins must be [safe and rooted][safety]. In particular their gaps $z=q-p$ lie in $[0,M]$, the root gap is zero if pinned, successors are injective, gaps agree along pinned arrows, and final gaps are positive with the prescribed highest differing bit. Every pinned zero lies on a pinned path from the root.

Final survivors give a state at the complete node with empty pins. Indeed the row density exceeds one half, so the probability of $j\ge1$ fixed labels is at most $2/(LM)^j$.

## The key test with many premises

Take any state. For each row allow **any** list of fewer than $B$ sets of at most $h$ vertices each, depending on the row. We need one pair in the state that is safe on **each set separately**. Requiring safety on their union would make the argument fail. For example, safety on all vertices forces zero gap along the entire root path, contradicting the final rule.

First fix a row. Mark every ordered pair from one layer to the next whose endpoints occur together in a listed set. A set with $e$ even-layer vertices and $o$ odd-layer vertices marks at most $eo\le\lfloor h^2/4\rfloor$ pairs. Write $I$ for the pins and $P$ for those vertices together with their prescribed successors, so $|P|\le2h$. Among transitions from layers $h+1,\ldots,w$ there are at least $(w-h)(n-2h)^2$ pairs with both ends outside $P$. At least one such pair $(a,b)$ is unmarked.

Construct the successor choices on all true copies as follows.

* Take the prescribed arrows from pins and include isolated pinned final vertices. Injectivity gives disjoint path segments. Extend the prescribed gaps to their successor endpoints. The zero segment is the one from the root, ending by layer $h$, or add the root alone with gap zero if unpinned. Every remaining segment has a constant positive gap.
* Give each segment its own path through all nonroot layers and the root path the specified edge $(a,b)$. At each nonroot layer reserve the vertices already prescribed on the paths and fill their empty slots injectively. This works because there are at most $h+1$ paths, and neither endpoint of the chosen edge was occupied. Match leftover vertices in consecutive nonroot layers by arbitrary bijections to make additional paths. This gives [injectivity into the next layer][points], even if vertex numbers repeat between layers.
* Along the root path change the gap from zero to one at exactly $(a,b)$. Keep every other forced path's gap constant, and give extra paths gap one. This preserves all pins and makes every final gap positive. At every unpinned vertex ask for the entry at its true copy with $q=p+z<2M$, using the chosen successor or, at the end, the highest differing bit of $p,q$, at most $k<n$. Pinned entries stay fixed.

Only the chosen edge violates gap equality. No listed set sees both its endpoints. Thus granting the request suffices. This is the step that differs from the [two-premise extension][extend]. It allows the union of requested sets to be the entire game.

There remains a probability issue. The chosen edge and paths can depend on the row. Nevertheless every gap belongs to the **same fixed set** consisting of 0, 1 and the pinned gaps. Given $j$ requested coordinate-entry pairs, either they conflict or they specify true copies at $j$ different unpinned vertices. Each $q$ leaves at most $h+2$ choices of $p$. Spread and a union bound give containment probability at most $\delta^j$ for $\delta=(h+2)w/(LM)$.

Apply the [finite probability lemma](../../circuit-rows/Fragments.md) to requests on at most $N$ coordinates with alphabet size $Q=2nM$, $s=1+\lfloor\log_2 N\rfloor$ and $H=\lceil\log_2(2s/\theta)\rceil$. Its condition holds eventually since
$$
64Q\delta(2H+s)=\frac{64(h+2)(2H+s)}{160w\ell}=O_D(1/w).
$$
Here $H,s=O_D(\log w)$. Conditional on the pinned entries the remaining coordinates are independent and uniform in the ambient column space. At most $s2^{-H}\le\theta/2$ of those columns miss all supported requests. The state's columns have density greater than $\theta$, so one grants a request from a state row. This proves simultaneous safety.

**Can this extension step tolerate arbitrarily many sets?** No, and its leading constant is forced. Partition the source layer of every transition into blocks of size at most $a=\lfloor h/2\rfloor$, and the target layer into blocks of size at most $b=h-a$. List every union of one block from each side. This takes
$$
\left\lceil n/b\right\rceil + w\left\lceil n/a\right\rceil\left\lceil n/b\right\rceil=(1+o(1))B
$$
sets including the first transition from the singleton root. For any pair, the arrows on its actual root path now each have both endpoints in a listed set. Safety on each set separately forces every gap on that path to equal zero, yet its last gap must be positive. This obstruction already applies with empty pins and full row and column spaces. It establishes sharpness for this simultaneous safety test only, with no claim that a matching proof exists.

## Descending and returning to the original scores

Suppose every frontier has fewer than $B$ members. Choose the earliest small node with a state. It cannot be a leaf by simultaneous safety on the one or two vertices of its weight and the [safe-bit lemma][safety]. At each frontier member ask for the pins selected for the state row at that earlier member, or the weight endpoints if a leaf. This is legitimate since the state uses incoming survivors and all those earlier prunings have already taken place.

The resulting pair belongs to some frontier triangle, which cannot be a leaf. Keep only that member's pins. As in the [original descent][descent], shift down all zero-gap pins disconnected from the root if there are any. No arc crosses the shifted set by gap equality and uniqueness of predecessors. Neither the root nor a final vertex moves. The copies stay fixed and the displaced gaps become strictly positive. The chosen attainment gives incoming rows spread over the shifted pins with no smaller score. The dense column guarantee gives incoming columns with the same pinned entries and no larger score. Their product stays inside that earlier triangle, contradicting minimality. This proves the bound on $B$.

Finally, in the **original** representation the section count is at most the number of row scores and at most one plus the number of column scores. Both score counts therefore exceed $R_*-1$. In the line map they are obtained from the two integer half sums, up to sign and translation. An arbitrary right-hand side cannot increase either count. In a half with $V$ Boolean variables, if $t$ coefficients have magnitude at least $2^b$, fixing their bits leaves at most $2V2^b+1$ integer sums. Hence
$$
R_*-1 < 2^t(2V2^b+1).
$$
Since $V$ is polynomial and [renaming][rename] preserves the coefficients, the claimed bound follows. The circuit conclusion uses the original wire values directly.

## Checks and limits

[Python](tracks.py) enumerates rooted pin sets, gaps and injective successor choices on two small layered graphs. It tests **every** free choice of the exceptional edge in the indicated layers, checks that no other arrow changes gap and checks the probability inequality separately on standard parameters. See the [output](tracks.log). [Lean](Frontier.lean) checks the pair budget, existence of an unmarked candidate from the cardinality inequality, and the zero-path contradiction. Consecutive-layer pairs are encoded even-layer vertex first, a one-to-one encoding since the layers determine the direction. The construction of the candidate set, probability argument and derivation analysis are by hand. The [Lean output](Frontier.log) uses Lean 4.34.1 and matching Mathlib with automatic implicit arguments disabled. These small graphs test the path construction only. They do not meet the asymptotic assumptions. The conclusion concerns connected occurrences in a derivation. It does not lower-bound the number of distinct coefficients or prove that a particular line from [the earlier example](Rows.md) is indispensable in all proofs.

With the Mathlib search path configured, reproduce the checks with

~~~sh
python3 -B tracks.py | diff -u tracks.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Frontier.lean | diff -u Frontier.log -
~~~

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/intro.tex#L12-L29
[game]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/game.tex#L5-L37
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L138-L154
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L108-L149
[dag]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L116-L134
[cp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/SmallCoefficients.lean#L16-L59
[real]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/RealCircuits.lean#L24-L48
[shift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L9-L29
[dense]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L32-L43
[safety]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L58-L80
[points]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Safe.lean#L21-L46
[extend]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L82-L94
[descent]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L97-L116
[rename]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Separation.lean#L15-L46
