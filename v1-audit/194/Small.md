# Note 194 · Can witnesses of bounded rank pass arbitrarily many derived steps?

**No, even if the subgroup changes at every step.** Write $D^0 P=P$ and $D^{i+1}P=[D^iP,D^iP]$. Suppose $P$ is a finitely generated subgroup of the [height kernel][line] and $a\in D^{3r}P$, where $r\ge1$. Then

$$
-\chi(P)\ \ge\ \frac{5r}{8}-\frac12,\qquad
d(P)\ \ge\ \left\lceil\frac{5r}{8}+\frac12\right\rceil .
$$

Here $d(P)$ is the least number of generators. **The bound on Euler characteristic is sharp.** We do not claim exact generator counts in general. Since every perfect subgroup has zero height, this rules out the subgroup containing $a$ required by [Howie's theorem][tower]. Together with the tape calculation, this gives the contradiction used in [Theorem 1.3][last] and the [presentation argument][gap].

## Cutting the subgroup graph

Use the Bass–Serre tree of [the line][line]. The vertex groups $A_i,B_i$ have orders 6 and 24. The edge from $A_i$ to $B_i$ has order three and the next has order two. Mark the edge from $B_{-1}$ to $A_0$ with stabilizer $\langle a\rangle$.

There is a connected $P$-invariant subtree containing this edge with finite quotient. Take all translates of the edge and paths from its first endpoint to the images of that endpoint under a finite generating set. The resulting graph of finite stabilizers presents $P$. Discard all edges with trivial stabilizer and retain the component of the marked edge. Its group $Q$ is a free factor, so the retraction retains $a\in D^{3r}Q$. Trim unmarked leaves whose edge group equals their vertex group. This does not change $Q$.

**For every $-r\le i\le-1$ there must be a vertex of type $B_i$ with the full stabilizer of order 24.** Otherwise map $Q$ to the part of the line starting at $B_i$ and continuing right, as follows.

* Kill all vertex groups strictly to the left of $B_i$. At each vertex over $B_i$ keep its subgroup if its order is prime to three. Otherwise this proper subgroup is cyclic of order three or six. Cube its elements to kill all incoming groups of order three while retaining the central involution. These facts follow from the [matrix model][matrices] and are checked by [enumeration](small.py).
* Keep the stabilizers to the right, identifying each with a subgroup of its model vertex group. Each remaining edge has conjugate images at its ends in the suffix. Indeed its two embeddings differ from the model inclusions only by conjugations in the respective vertex groups, and the involution at $B_i$ is central. Killed edges have two trivial images.
* Root a spanning tree at the marked $B_{-1}$ vertex, with the marked edge in the tree. Conjugate vertex maps successively to match along the tree and map the other stable letters to the required conjugators. The root still sends $a$ to $z_{-1}=a$.

This is impossible. On the [endless tape][tape], the suffix beginning at $B_i$ fixes every cell strictly to the left of position $i$ relative to the head. Three derived steps fix one more cell, since its multiplier is a homomorphism into $\mathrm{SL}_2(\mathbb F_3)$, a group of derived length three. After $3r$ steps the cell at position $-1$ is fixed, while $a$ negates it. See [the depth calculation](Depth.md).

The component must also reach $A_{-r}$. Otherwise all its vertices are in the suffix beginning at $B_{-r}$, and the same construction with unchanged vertex maps gives the same contradiction.

## Counting the necessary stabilizers

For a finite graph of finite groups, $-\chi$ is the sum of reciprocal edge orders minus the sum of reciprocal vertex orders. Root a spanning tree at the marked $A_0$ vertex. Its contribution is at least $-1/2$. Each other vertex contributes the reciprocal of its incoming edge order minus the reciprocal of its own order, a nonnegative amount. Each edge outside the tree contributes its full reciprocal.

Include in the tree a shortest path from the root to any vertex over $A_{-r}$. This path may double back in the line. For each of the $r$ levels crossed, it must enter a $B_i$ on an order-two edge and leave on an order-three edge at least once. Such a vertex has order at least six, so contributes at least $1/3$. If it has order 24 the contribution is $11/24$. Otherwise a separate full vertex of that type contributes at least $1/3-1/24=7/24$. This covers the missing $1/8$ with $1/6$ to spare.

Each intermediate $A_i$ crossing enters on an order-three edge and leaves on an order-two edge. It has order six and contributes $1/6$. We need one last $1/6$ at the left endpoint. If the endpoint has order six we have it. Otherwise it has order three and cannot be a leaf after trimming. A cycle anywhere gives at least $1/3$ from an edge outside the tree. In a tree, following a branch beyond this endpoint ends at an unmarked leaf with a proper edge inclusion, worth at least $1/6$. If that leaf was already used as a separate full vertex, its spare $1/6$ suffices. This proves $-\chi(Q)\ge -1/2+r(11/24+1/6)$. Free factors omitted above can only increase $-\chi$ when restored.

For clarity, the Euler formula follows by taking a finite-index normal free subgroup, available by [virtual freeness][virtual]. At index $b$, each vertex or edge of stabilizer order $s$ has $b/s$ lifts. The free subgroup thus has rank $1-b\chi$. Schreier's bound gives $1-b\chi(P)\le1+b(d(P)-1)$, proving the generator bound.

The segment from $A_{-r}$ through $B_{-1}$ contains $a$ at depth $3r$ by [the explicit commutators](Depth.md). It has $r$ vertices of each type, $r$ edges of order three and $r-1$ of order two. Its Euler characteristic gives equality. At depth 48, for example, **at least eleven generators** are necessary. The enumeration and numerical examples are in [small.log](small.log). The tree argument is a written proof.

## Exact generator minimum for the first three steps

Two generators suffice simultaneously for depths one, two and three. In the segment $A_{-1},B_{-1}$ suppress the index $-1$ on the letters for this paragraph. Take $g=av$ and $h=u$. Since $a$ conjugates $u$ to its inverse,

$$
g^{-1}hg=v^{-1}u^{-1}v.
$$

With [the specified matrices][matrices], this is $\left(\begin{smallmatrix}2&2\\1&0\end{smallmatrix}\right)$, outside $\langle u\rangle$. It and $u$ generate $B$, since no proper subgroup in the enumeration contains two distinct groups of order three. We recover $v$, then $a=gv^{-1}$, then $b$ from $u=ab^{-1}$. Thus the pair generates the segment and its third derived subgroup contains the original $a_0=z_{-1}$. A cyclic subgroup cannot witness even the first step.

[line]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/group.tex#L39-L43
[tower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/tower.tex#L3-L8
[last]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/theorems.tex#L3-L5
[gap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Gap.lean#L19-L26
[matrices]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/group.tex#L13-L29
[tape]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Group/Peeling.lean#L48-L94
[virtual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/group.tex#L31-L37
