# Note 183 · Which parts of the clique algorithms can be interchanged?

**Both main theorems survive.** Finding [94](Greedy.md) changes two terms in the calculation by exactly 720 on an ordinary graph with no 6-cliques. The changes cancel. Pairing one construction’s main term with the other’s correction would report **one 6-clique instead of zero**. The [actual proof][assembly] uses the same batches for both terms.

For [88](../../resource-counts/Uniform.md), the graph algorithm may depend on the clique size. We checked a stronger uniformity property of the arithmetic reduction below. A single cost constant works across all clique sizes and multiplication exponents once each part has at least two vertices.

## A graph that distinguishes the two calculations

Use the [schoolbook parameter][school] $\delta=1/2$, $K=2$ and $n=256^5-1$. Identify the vertices with all but one point of the five-dimensional grid. Use the same embedding on both sides. The paper can pad with an isolated vertex. Take four vertices

$$
u=(0,0,0,0,0),\quad v=(2,0,0,28,232),\quad
a=(2,0,0,0,0),\quad b=(0,0,0,28,232).
$$

The pairs $p=(u,v)$ and $q=(a,b)$ have the same coordinate sum and squared distance 54,612. Both are dropped. The cross distance from $u$ to $b$ is 54,608, so this row is kept. In the [paper][color], $u,a$ must have different colors because they differ in just one coordinate. In the [formal construction][near], only unit steps count as neighbors at these parameters. Process $u,a$ first in the [displayed loop][loop]. Each sees only zeros and gets color 1. This is one permissible order. The [earlier collision proof](Greedy.md) gives analogous rectangles for **every** order and restriction, with the four points chosen accordingly.

Add vertices $y,z$ and two sets $L,R$ of sizes 18 and 20. Write $X=L\cup R$. Give these 40 vertices distinct coordinates $(10,i,i^2\bmod 41,0,0)$ for $0\le i<40$. Choose the omitted point outside the 44 vertices. Include exactly these edges.

* All edges between $L$ and $R$, and all edges from $X$ to each of $u,b,y,z$.
* The six edges $yz, yu, yv, za, zb, ab$.

Every other vertex is isolated. No 5-clique exists. The vertices $v,a$ have degrees 1 and 2. The rest lie in four independent sets $L,R,\{u,z\},\{b,y\}$. There is a 4-clique using $y,z$ and one vertex from each of $L,R$.

### Why these are the only 720 contributions

Expand the [main term][terms] on this adjacency matrix. A contribution from ordered pairs $(i,j),(h,l)$ needs four mutually adjacent vertices $x_1,x_2,Y,Z$. Both $x$ vertices must neighbor $i,l$. Also $Y$ neighbors $i,j$, $Z$ neighbors $h,l$, and $h,l$ are adjacent.

There is no diagonal term because the graph has no 6-clique. Swapping a pair cannot contribute either. It would give $i=l$ adjacent to the whole 4-clique. For distinct unordered pairs, equal coordinate sums occur only for $\{u,v\},\{a,b\}$. For the 40 added points, the sum of two indices and the sum of their squares determine their unordered pair modulo 41. The first coordinate separates the three types of sum, and the last two distinguish anchors with equal first coordinate in mixed sums.

Of the two unordered pairs, only $\{a,b\}$ is an edge, so it must come second. Since $i,l$ each need three neighbors, $i=u,l=b$. Hence $j=v,h=a$. Then $Y=y$, $Z=z$, and $x_1,x_2$ are the two ends of an ordered edge between $L$ and $R$. This gives $2\cdot18\cdot20=720$ terms.

| Procedure | Main | [Correction][correction] | Difference |
|---|---:|---:|---:|
| Paper | 0 | 0 | 0 |
| Displayed first-fit order | 720 | 720 | 0 |

Each nonzero cross term is subtracted once in the kept row $(u,b)$. Either mixed calculation gives absolute value 720, hence 1 after the [formal conversion][divide] by $6!$. This is a test of a potential transfer error. [Lean’s proof][assembly] chooses one partition and passes it to both computations. The [paper’s proof][proof] uses the same partition throughout as well.

This example does not depend on getting a favorable order. For any first-fit order take one of the [forced rectangles](Greedy.md) and assign the four roles in the same way. Its sides are parallel to the first axis and to a nonzero vector in the other four coordinates, so the diagonals give the sole collision of distinct unordered sums among the four anchors. Add each new vertex $w$ avoiding every old vertex, every $w+c=d+e$ and every $2w=d+e$ with old $c,d,e$. With $m\le43$ old vertices this excludes at most $m+(m+1)\binom{m+1}{2}$ points, fewer than $n$. All the counting arguments still apply. The graph may depend on the order.

The same pair can distinguish the two terms over **every field** in [Theorem 1.2][field], including characteristic two where 720 vanishes. Use independent part weights. Let the edges within the four parts of $x_1,x_2,Y,Z$ select a single tuple, set the $U,Y$ and $V,Y$ edges to select $p$, and the $U,Z$ and $V,Z$ edges to select $q$. Set all remaining weights to one. There is just one cross term and no diagonal term. More generally this selects any ordered pair of distinct pairs. Thus the [kept-cross condition][cross] is necessary for this subtraction rule on all weights. Both constructions [satisfy it][kept].

## What must be uniform in the cost bound?

[Theorem 1.1][main] chooses the saving before $K$. The [machine][machine] comes after $K$ and before $n$ and the graph. [Lean][time] follows this order. The [fixed multiplication argument](../../audit-dec27/fixed183/README.md) even lets the same multiplication identity serve all $K$ when $\omega>2$. It does not give a single graph machine with a new input $K$.

For the arithmetic problem, [the paper][constants] permits constants depending on $K$ and the exponent. In [BlackBox][black] the charges are fixed before $\tau$ but the big-O constants need not be. Simply raising a cost bound $C n^\alpha$ to an [unbounded power][price] introduces an unbounded factor $C^p$ when $C>1$.

**Stronger bound.** Fix $\gamma>0$. There are $D<\infty$ and $r>0$ depending only on $\gamma$ such that, for each $K,n\ge2$, one [integer polynomial program][program] has

$$
 s+\sum_{\text{calls of order }N}N^\tau\le D n^{K\tau(1-r)}
 \qquad\text{for every }\tau\ge2+\gamma.
$$

Here $s$ counts the scalar operations outside the calls. The program can depend on $\gamma,K,n$.

1. Set $\sigma=2+\min(\gamma,1)$. Use the [programs at this one price][price] with a common saving $0<e\le1$, decreasing it if necessary. For each fixed $K$ they cost at most $C_K n^{K\sigma-e}$ for every $n\ge2$, by enlarging $C_K$ over finitely many sizes.
2. Put $K=2j+t$ with $t=0,1$ and $a=e^2/6$. If $ej\le2$, then $K\le3j\le6/e$ and $Ka\le e$. Only finitely many $C_K$ occur here.
3. For $ej>2$, enumerate the choices in $3t$ leftover parts. Group the other parts into six groups of $j$ with $n^j$ tuples each. Each edge between groups gets the product of its constituent cross weights. Attach each group’s internal product and its edges to the leftover vertices to one incident edge, once per group. Multiply the six-part answer by the leftover internal product, then sum over the choices. Every monomial appears exactly once. This uses no division. Constructing all weights per choice costs $O(j^2 n^{2j})$ scalar operations, bounded by an absolute constant times $n^{j(2\sigma-e)}$ since $2\sigma-e\ge3$ and $j^2/2^j$ is bounded. The six-part call has the same bound with constant $C_2$. Now $3t+j(2\sigma-e)\le K(\sigma-a)$ since $ej-(3-\sigma)t\ge ej/2\ge Ka$.
4. Thus one constant $C$ works for every $K,n\ge2$ at price $\sigma$ with exponent $K(\sigma-a)$. Put $b=a/2$ and $r=b/\sigma$. Whenever $C\le n^{Kb}$ the cost is at most $n^{K(\sigma-b)}$, so each call has $N\le n^{K(1-r)}$. Raising its price to exponent $\tau$ multiplies its charge by at most $n^{K(1-r)(\tau-\sigma)}$. This also covers the scalar operations, and gives the stated exponent. Calls of order zero have no outputs and may be omitted.
5. Only finitely many $(K,n)$ fail that last cutoff, because $n\ge2$. For these use exhaustive scalar evaluation with no calls. Increasing $D$ once covers all of them simultaneously for every $\tau$.

The restriction $n\ge2$ matters for this stronger claim. At $n=1$, a common constant for unbounded $\tau$ forbids every call of order at least two. The output is one monomial in $\binom{3K}{2}$ distinct variables. The binary scalar and order-one gates feeding it need at least $\binom{3K}{2}-1$ operations, by counting edges in the connected dependency graph. This is unbounded in $K$. The original asymptotic statement has no such problem.

## Reproduction and scope

~~~sh
python3 -I -B graph.py
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Uniform.lean
~~~

[graph.py](graph.py) enumerates all potentially nonzero assignments on the 44 active vertices before using color equality. The [output](graph.log) compares the batch expansion against a separate sum over kept rows using the inner indices of the correction. [Uniform.lean](Uniform.lean) checks the size split, both exponent inequalities, the list charge comparison and the final exponent identities in [five reports](Uniform.log). The grouping, asymptotic deductions and graph interpretation are written proofs. We also replayed the [earlier finite check](greedy.log). We did not execute the full grid or recompile the upstream project.

[school]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Schoolbook.lean#L15-L23
[color]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/batches.tex#L14-L20
[near]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L109-L124
[loop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Background/Loops.lean#L39-L82
[terms]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/algorithm.tex#L13-L44
[correction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/algorithm.tex#L45-L54
[divide]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Counting.lean#L44-L52
[assembly]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Algorithm.lean#L17-L33
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/algorithm.tex#L56-L72
[field]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/intro.tex#L23-L35
[cross]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching.lean#L9-L28
[kept]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L136-L152
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/intro.tex#L11-L13
[machine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Definitions.lean#L36-L48
[time]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Time.lean#L53-L101
[constants]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/batches.tex#L1-L5
[black]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Statements.lean#L34-L42
[price]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Operations.lean#L42-L74
[program]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Definitions.lean#L82-L97
