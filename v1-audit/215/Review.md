# Note 215 · Can one keep the given flow when undoing a contraction?

**In the proof of Theorem 1.4, yes. In the general contraction lemma, no.** On a graph with minimum odd cut three, a flow on the contraction can require nine units across a cut that can carry only six. The formal lemma still holds. It guarantees the existence of a flow on the original graph.

The [comment on the lemma][lemma] says a subgraph can “absorb any outflows.” The [formal predicate][predicate] and the [paper’s proof][paper] need less. The proof keeps old values **modulo** the flow parameter $r$. [Rounding][round] can change an old edge value by $r$, including reversing its sign. We checked when that distinction matters. This tests the step used to derive the [strict flow bound and Seymour’s 6-flow theorem][odd]. The [earlier domain check](../../proof-scope/Flows215.md) concerns the subsequent integer conversion.

## The two thresholds

Contract an induced subgraph $H$ with at least two vertices to one vertex. Let $D$ count the edges leaving $H$ in the undirected graph. Fix an integer $m\ge2$, assume $\tau(H)\ge m$ and take $r=2m/(m-1)$. A circular $r$-flow is a conserved signed current of absolute value between $1$ and $r-1$.

| Given a flow on the contraction, can its old values be kept? | Always through | First failure |
|---|---:|---:|
| After **any** valid choice of interior residues | $D=2m-1$ | $D=2m$ |
| With a **suitable** choice of interior residues | $D=2m+1$ | $D=2m+2$ |

Both upper limits concern guarantees for all graphs with the indicated strength. For an individual graph with more exterior edges the extension can still work.

## The cut test

Keep the exterior signed values $f$. Write $b(v)$ for the net outward current from $v\in H$ on exterior edges. The sum of $b$ is zero by conservation at the contracted vertex. Choose a reference direction for each internal edge. By the [interval theorem][interval], there are internal representatives $x_e\in[1,r-1]$ with

$$
z(v)=\frac{\partial x(v)+b(v)}r\in\mathbb Z.
$$

Indeed, use intervals $[1/r,1-1/r]$ and target $-b/r$, then multiply by $r$. This works whenever $1-2/r\ge1/\tau(H)$. Fix **any** such $x$. To finish, choose a zero-one vector $y$ on the internal edges with boundary $z$. Then $x-ry$ gives the required internal values.

Consider a nonempty proper subset $X$ of $H$. Of its $c$ internal cut edges, let $a$ point out of $X$. The sum $z(X)$ satisfies

$$
r z(X)\le (r-1)a-(c-a)+b(X)=ra-c+b(X).
$$

Consequently **$b(X)<c+r$ suffices** to give $z(X)\le a$, by integrality. If this strict test holds for every $X$, the [integer Gale–Hoffman theorem][gale] with bounds zero and one supplies $y$. The whole-set equality holds since $z$ sums to zero. Complements give the opposite inequalities.

The absolute value of $b(X)$ is at most $\lfloor D/2\rfloor(r-1)$. Each of $X$ and its complement in $H$ has to account for that much net current, and one has at most half the exterior edges. For integer strength threshold $m$, every internal cut has $c\ge m$. When $D\le2m-1$ the test follows from

$$
|b(X)|\le(m-1)(r-1)<m(r-1)=m+r\le c+r.
$$

For $D\le2m+1$ we get only $|b(X)|\le c+r$. Keep the same exterior flow and repeat the construction at each $\rho>r$. The intervals are wider and $|b(X)|<c+\rho$. Taking a convergent subsequence as $\rho$ decreases to $r$ gives an extension at $r$, since all bounds are closed and the graph is finite. This argument allows a fresh choice of residues.

## Where the proof of Theorem 1.4 lands

The [paper][paper] splits off edges until all remaining degrees are $\lambda$. The [Lean induction][induction] also allows isolated vertices and ignores loops in the degree count. Both choose a subgraph of strength $t>\lambda/2$ or greater, and a parameter $r<2\lambda/(\lambda-2)$ with $1-2/r\ge1/t$.

Let $s$ and $e$ count the vertices and nonloop internal edges of $H$. The partition into singletons gives $2e\ge2t(s-1)>\lambda(s-1)$. Consequently $D\le\lambda s-2e<\lambda$. Every internal cut has $c\ge t$. Even for nonintegral $t$,

$$
|b(X)|\le\frac{\lambda}{2}(r-1)<\frac{\lambda}{2}+r<c+r,
$$

where the middle inequality is exactly $(\lambda-2)r<2\lambda$. Thus every modular completion permits rounding while retaining **all** exterior values. Independently, the [actual formal proof][preserve] keeps only the modular representatives and then rounds on the whole graph. That route needs no degree bound at the contraction lemma itself.

## Both first failures on explicit graphs

Join $u$ to $v$ with $m$ parallel edges, forming $H$. Add $j$ paths of length two from $v$ back to $u$, each with a new middle vertex. From the first middle vertex add $2m-1$ internally disjoint paths of length two to a new vertex $w$. This last group ensures an actual odd cut of size $2m-1$.

Every cut separating $u,v$ crosses at least $m+j$ edges. One separating the two ends of the last group crosses at least $2m-1$. All other cuts are even. The singleton $w$ realizes equality. Also $H$ maximizes induced density. Place $u,v$ first, then $w$, then the middle vertices of the original paths, then the remaining vertices. Each vertex has at most $m$ earlier neighbors counting multiplicities. Every induced subgraph on $s\ge2$ vertices therefore has at most $m(s-1)$ edges. The graph has degree-two vertices, so the regularity step of the actual proof has yet to run.

Give each of the $j$ paths the value $r-1$. On the last group use $m$ paths of value one and $m-1$ going back with value $m/(m-1)$. This is a flow after contraction. The interior must send $j(r-1)$ from $u$ to $v$ to keep the given values.

* **$j=m$.** The only way is to put $r-1$ on every internal edge. But $x_e=1$ on every internal edge is also a valid modular completion, since $m(r-1)-m=r$. Subtracting $r$ from any of these representatives cannot increase their sum.
* **$j=m+1$.** The demand exceeds the entire internal capacity $m(r-1)$. At $m=2$, $r=4$ and three exterior paths each carry three units. This is the nine-versus-six example.

In either case change one return path from $r-1$ to $-1$. Put $(j(r-1)-r)/m$ on each internal edge. This is one in the first case and $r-1-1/m$ in the second. All bounds and conservation now hold, and all exterior residues agree. This explicitly recovers the conclusion actually used.

## Checks and limits

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Port.lean
python3 -I -B ports.py
~~~

[Port.lean](Port.lean) checks the cut arithmetic after clearing denominators, including the strict step and both thresholds. Compare [five reports](Port.log). The [exact replay](ports.py) checks all 449,272 nonempty vertex subsets on the eight examples for $m=2,3,4,5$. It checks the flows at both the paper’s parameter and Lean’s choice $t=\lambda/2+1/(n+1)$, adjusting the representatives to $(j(r-1)-r)/m$. It also checks 22,878 possible demand and residue totals for a bundle of $m$ edges with $m-1$ exterior edges at each end, on the grid of denominator $m-1$. These counts appear in [ports.log](ports.log). The general graph argument, the limit and the application of the two cited theorems are written proofs. No full upstream build was performed.

[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/OddCuts/Contraction.lean#L87-L93
[preserve]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/OddCuts/Contraction.lean#L95-L136
[predicate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Definitions.lean#L86-L107
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/odd.tex#L27-L39
[odd]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Statements.lean#L90-L104
[induction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/OddCuts.lean#L18-L52
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/rounding.tex#L15-L21
[interval]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intervals.tex#L7-L13
[gale]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs/Flows.lean#L67-L73
