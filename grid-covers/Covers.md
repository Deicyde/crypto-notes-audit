# Finding 55 · Exactly 577 independent solutions, and a sharp bound for every further cover

The [4,096-sheet example](https://github.com/Deicyde/crypto-notes-audit/blob/1d382fee744437b2a8d66502da89a20c0635aa52/additional-checks/Graph-covers.md) has **577 independent solutions**. The previous bound was 2,048. Its normalized nullity is $577/4096$, about $0.14087$. It attains the largest possible dimension among connected double covers of that 2,048-sheet ring.

More generally, take the [paper's $n$-sheet ring](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/idea.tex#L3-L14) and any finite cover of it with $r$ sheets and $c$ connected components. Then
$$
\boxed{\dim S\le 288r+c,\qquad \nu=\frac{\dim S}{nr}\le\frac{288+c/r}{n}.}
$$
Both bounds are sharp for every $n,r\ge1$ and $1\le c\le r$. The argument allows arbitrary matchings of the lifts of each edge, including covers that are irregular even over the ring. In particular the original ring has exactly 289 independent solutions, in agreement with [the paper's description of solutions copied from the grid](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/idea.tex#L27-L29).

[RingExample](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L139-L147) formally gives $1024/n$ only for subgroups normal in the original grid group $H$. [The formal round-the-ring argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Ring.lean#L29-L44) and [the normalized bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Ring.lean#L65-L80) use quotient groups. The stronger statement above is a written result on graph covers. [The companion report](Chains.md) applies it to the specific chains in the main proof. A [separate calculation](Exact.md) gives the exact nullity after intersecting the irregular example with every congruence level.

## 1. A counting lemma for finite graph covers

Each vertex of the base graph is a row with label $b$ or a column with label $a$ in a field. The edge at their crossing carries the common value $X_b(a)=Y_a(b)$, where the two polynomials have degree less than a fixed $k\ge1$. Each line copy in a cover has its own polynomial. A cover replaces each edge by a perfect matching between the $r$ lifts of its endpoints. At each vertex, distinct neighbors have distinct labels. The [grid in the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/idea.tex#L3-L5) has $k=17$.

Suppose a finite connected base graph of this kind can be built by the following operations.

1. Start with a complete bipartite graph on $k+1$ rows and $k+1$ columns.
2. Add a vertex with edges to $k+1$ existing neighbors on the opposite side.
3. Add a further edge between existing vertices.

The last two operations may be repeated in any order. For **every** $r$-sheeted cover of the final graph with $c$ components, the dimension of its solution space is at most
$$
(k^2-1)r+c.
$$
At each stage use the part of the cover above the graph built so far. We prove that the dimension minus the number of components never increases.

### The starting block gives equality

For $k+1$ distinct field elements $t_i$, values $v_i$ lie on a polynomial of degree below $k$ precisely when
$$
\sum_{i=0}^k \alpha_i v_i=0,\qquad
\alpha_i=\left(\prod_{j\ne i}(t_i-t_j)\right)^{-1}.
$$
This is the leading coefficient of the interpolation polynomial of degree at most $k$. All weights are nonzero, and the polynomial is unique.

For each edge in the lifted starting block, multiply its value by the two interpolation weights of its row label and column label in the respective label sets. The constraint at every vertex now says that the sum of incident rescaled edge values vanishes. Negate the equations on one side. This is the oriented incidence matrix, also in characteristic two. Its rank is the number of vertices minus the number of components, because its left kernel consists of vectors constant on components. The starting dimension is therefore
$$
r(k+1)^2-2r(k+1)+c=(k^2-1)r+c.
$$

### One more edge

A further base edge cannot increase dimension. If its lifts merge old components, the dimension drops by at least the number of mergers. Indeed the old solutions include a separate constant on each component. On those constants the new equations identify the constants across each merger. Their rank is exactly the decrease in component count.

### One more vertex

Let the new vertex be a row, with column labels $t_0,\ldots,t_k$ at the chosen old neighbors. The column case just exchanges coordinates. For each of its $r$ lifts $\ell$, let $A_i(\ell)$ be the old component at the other end of edge $i$. Each old component contains the same number of lifts of every old base vertex, since the old base is connected and every lifted edge is a matching. Thus the multiset of $A_i(\ell)$ over $\ell$ is independent of $i$.

A lift's polynomial is determined by its incident values if it exists. Existence is one interpolation constraint. To lower-bound the rank of these constraints on old solutions, assign each old component $C$ an arbitrary polynomial $p_C(x)$ of degree below $k$ in the column coordinate alone. Give its rows this polynomial and its columns the corresponding constants. These are valid old solutions, with independent parameters $z_{Ci}=p_C(t_i)$ for $1\le i\le k$. Eliminating $p_C(t_0)$ by the interpolation relation gives the following constraint for lift $\ell$:
$$
\sum_{i=1}^k \alpha_i\bigl(z_{A_i(\ell),i}-z_{A_0(\ell),i}\bigr)=0.
$$

Draw arrows $A_0(\ell)\to A_i(\ell)$ for every $\ell$ and $1\le i\le k$. The weak components of this directed graph are precisely the new components. Incoming and outgoing counts at each old component agree by the multiset observation, including multiplicities. Every weak component is therefore strongly connected. For example, the set reachable from any vertex has no outgoing edge, hence no incoming edge and thus comprises its whole weak component.

Choose one root per weak component. For every nonroot $C$ choose one lift $\ell_C$ with $A_0(\ell_C)=C$ and at least one arrow from it moving closer to its root in directed distance. These are distinct lifts. **Their interpolation constraints are independent**, as follows.

For each $i$, define a map $f_i$ of the old components by $f_i(C)=A_i(\ell_C)$ for nonroots and by fixing every root. In a linear relation among the chosen rows, let $\lambda_C$ be the coefficient at $C$, extended by zero at the roots. Comparing coefficients of $z_{Di}$ and dividing by $\alpha_i\ne0$ gives
$$
\lambda_D=\sum_{C:f_i(C)=D}\lambda_C.
$$
For a map $f$ of a finite set this condition forces $\lambda$ to vanish off the cycles of $f$ and to be constant on each cycle. Indeed the same equality holds for every iterate, whose image eventually consists of just the cycles. On that image $f$ is a permutation. Thus $\lambda_{f_i(C)}=\lambda_C$ whenever $\lambda_C\ne0$. Following an arrow closer to the root would propagate any nonzero value all the way to a root with coefficient zero. This contradiction proves independence over **every** field. No division by any component size is involved.

The number of rows proved independent is the old component count minus the new one. This finishes the induction.

## 2. Why the lemma applies to the ring

In the [winding convention](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L139-L147), columns on sheet $i$ meet rows on sheet $i+1$ at crossings in $A\times A$, and on sheet $i$ otherwise. This follows directly from the [right translation in the equations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L25-L35). The row and column halves form $4n$ groups in a cycle. Each group has 32 vertices. Each neighboring pair gives a complete bipartite block. Start in any one block with 18 rows and 18 columns. Add the remaining vertices of its groups, then continue around the cycle, taking 18 neighbors in the previous group for each new vertex. Insert all remaining edges separately. The lemma gives $288r+c$.

This proof uses the matchings only. In group language, for any subgroup $N\le\ker(\mathrm{turns})$ of finite index in $H$, use the set $N\backslash H$ of cosets $Ng$ with the right action $Ng\mapsto Ng\gamma_{ab}$. That action is always defined. The [formal matrix action](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L19-L32) agrees when $N$ is normal. In the nonnormal case the equations still act on functions on this finite set and the denominator is still $[H:N]$.

## 3. Sharpness and the original nonnormal example

Take $r$ copies of the ring and change just one matching. In the notation of [the earlier permutation check](https://github.com/Deicyde/crypto-notes-audit/blob/1d382fee744437b2a8d66502da89a20c0635aa52/additional-checks/note195_ring.py), use the crossing $(33,33)$ on sheet 1 modulo $n$. At this crossing apply a permutation of the $r$ copies having $c$ cycles. All other matchings keep the copy index fixed. The underlying ring remains connected after deleting that one edge, since the edge belongs to a square. The lift consequently has exactly $c$ components.

On each copy use a different bivariate polynomial of degree below 17 in each variable, restricted to the labeled lines. These 289 parameters per copy act injectively, since evaluation on the full grid is injective in this degree range. The changed matching requires just that the value at $(33,33)$ agree along each cycle. This imposes $r-c$ independent conditions because the evaluation on each copy is onto, already using constants. This constructs $289r-(r-c)=288r+c$ independent solutions. The upper bound shows that there are no others.

For $n=2048,r=2$ and the transposition this is exactly the earlier cover. A turn around a winding rectangle advances the sheet. The switched crossing fixes a point above sheet zero and exchanges the two points above sheet one. Its conjugate by a turn therefore fails to fix the initial point, so the stabilizer is not normal in $H$. There are $2\cdot289-1=577$ independent solutions. More generally an $r$-cycle with $n,r>1$ gives a cyclic cover of the ring whose composite over the grid is nonregular for the same reason. Regularity affects which covers the formal quantifier reaches. It is unnecessary for the numerical upper bound.

## Evidence and limits

[The finite check](covers.py) tests the starting-block rank, the vertex step and concrete twisted examples. Run **python3 -B covers.py** and compare [covers.log](covers.log). It enumerates 1,296 three-sheet matchings over a $3$ by $3$ grid and 512 two-sheet matchings over a $4$ by $4$ grid after fixing the spanning-tree labels, with $k=2$ over the 64-element field. It checks 16,973 balanced patterns in the vertex step, and tests the 4,096-sheet permutation action and the 577-dimensional bivariate family. The general induction and the dimension calculation for the 4,096-sheet graph are written proofs. The check does not eliminate a matrix with millions of columns or rebuild the upstream Lean project.
