# Note 215 · Does real duality preserve odd cuts exactly?

**Yes. Every shortest odd cycle corresponds to a minimum odd cut on exactly the same edges, and conversely.** For a loopless primal graph this holds for every finite dual allowed by [Lean's definition][dual], even one with several components containing edges. [Corollary 1.5][proof] needs only that no shorter odd cut exists. We also counted the maps to the target cycle. One bridge in the original graph already makes a factor of two necessary when counting orientations by their Lean endpoints.

## From the real identity to arbitrary coefficients

Let $B_G$ and $B_D$ be the signed incidence matrices of the graph and its dual on the same named edges. A column is $+1$ at the tail and $-1$ at the head, with the entries canceling for loops. The [boundary][boundary] is multiplication by this matrix. The formal duality hypothesis is

$$
\ker_{\mathbb R} B_D=\operatorname{im}_{\mathbb R} B_G^T .
$$

The same equality holds with entries in **any abelian group**. The following argument deals explicitly with torsion in the coefficient group.

1. The integer matrix $B_DB_G^T$ vanishes over the reals, so its entries are literally zero. Every potential difference on $G$ is therefore a flow on $D$ over any coefficients.
2. For a signed traversal $c$ of any cycle of $G$, we have $B_G c=0$. Orthogonal complements over the reals give $c=B_D^T y$ for a real potential $y$. Subtract the potential at one root of each component of $D$ throughout that component. The result is integer valued, since walking from the root adds integer differences.
3. If $B_D f=0$ in the coefficient group, the signed sum $c^T f=y^T B_D f$ is zero. This uses only integer multiples of group elements. Define a potential on $G$ by integrating $f$ along a spanning forest, subtracting the edge value when traversing in its reference direction. Every remaining edge agrees by the signed sum around its fundamental cycle. This includes a pair of parallel edges and a single loop.

Orthogonal complements also give the reversed real identity, so the argument applies in both directions. No division or rank comparison over a residue ring is needed.

## What happens on the same edge set?

Work modulo two with $G,D$ reversed. The cut supports of $D$ are **exactly** the sets of edges giving even degree at every vertex of $G$. These sets decompose into edge-disjoint cycles by successively removing cycles. For loopless $G$ an odd member contains an odd simple cycle, since a two-edge cycle is even. Conversely every odd simple cycle, with any one edge chosen for each adjacent pair, itself forms a cut of $D$. Thus the two minima agree, including the case where neither exists. In particular, a minimum odd cut cannot have any extra edges. The statement concerns distinct edge sets, since several vertex subsets can give the same cut.

The [formal odd-cut step][odd] proves the required direction by a two-coloring contradiction. It uses the implication from tensions to flows. The [later potential step][proof] uses the other implication. The real identity is sufficient for both. A bridge of $G$ becomes a loop of $D$ because it lies in no even edge set, hence no dual cut. Every nonloop would be in a singleton-vertex cut.

## Exact number of maps

Take $m=2k+1$ with $k\ge1$. Let $c(G)$ count connected components, including isolated vertices. Let $L$ be the number of loops in $D$. Write $O_m(D)$ for the number of [balanced orientations][orientation] of $D$ modulo $m$, with edges named and an orientation specified by its tail and head functions. For loopless $G$,

$$
\#\operatorname{Hom}(G,C_m)=m^{c(G)}2^L O_m(D).
$$

Indeed a map to $C_m$ gives a potential modulo $m$ with differences $+1$ or $-1$. The identity over these coefficients says that its differences are precisely the signed unit flows on $D$. Each such flow has $m$ potential choices on each component of $G$. On $D$ each nonloop sign specifies whether to reverse its reference direction. On a loop the two signs are distinct but give the same ordered endpoints. Both contribute zero boundary. This accounts for $2^L$ and also explains why the distinction cannot affect existence.

For a check on [the floor operation][floor], given a map $a$, choose $t_v$ to represent $-ka(v)$ in $\{0,\ldots,2k\}$. Along every edge the absolute difference is $k$ or $k+1$. Thus $x_v=t_v/k$ gives a potential of the required kind, and $2\lfloor kx_v\rfloor\equiv a(v)\pmod m$. Shifting $x$ by $-1/(2k)$ returns the same map shifted by $-2$, including at vertices where $t_v=0$.

## Test at the stated girth threshold

Join two vertices by three internally disjoint paths of lengths $3,4,4$. Attach a leaf to one endpoint, add a separate seven-cycle and add an isolated vertex. This simple planar graph has odd girth seven. Take as dual a triangle with bundles of $3,4,4$ edges directed cyclically, a loop for the leaf edge and seven parallel edges for the cycle. The seven-edge bundle may meet the triangle in one vertex or form a separate component. Orient the primal paths consistently between their endpoints and the cycle cyclically. Arbitrary simultaneous reference reversals on paired edges preserve the identity.

In either layout the distinct dual cuts have sizes $0,7,7,7,8,14,14,15$. The two layouts give the same counts at $m=3$.

| Quantity | Count |
| --- | ---: |
| Balanced endpoint orientations | 9,324 |
| Signed unit flows | 18,648 |
| Maps to the triangle | 503,496 |

For a direct check, there are 222 triangle colorings of the three paths with the first endpoint fixed. The leaf contributes a factor two, the seven-cycle has 42 closed walks from a fixed starting color, and each of the three connected components has three choices of initial color. This gives $222\cdot2\cdot42\cdot3^3=503496$.

The [script](dual.py) checks the real identity by orthogonality and complementary incidence ranks. It enumerates every dual cut and checks that the number of distinct even supports found reaches the binary cycle-space size. It counts endpoint orientations by accumulating boundary residues and counts maps independently by walks in the target cycle. The tests include the analogous simple examples at moduli 5, 9 and 15, and a parallel-edge variant with path lengths $1,1,6$. Both layouts at modulus three and two further graphs at moduli five and nine are checked on every map normalized at the component roots, including the negative floor test.

Run `python3 -I -B dual.py` and compare [the transcript](dual.log). The general argument above is a written proof. It assumes the real identity provided by [planar duality][planar] and does not independently construct a drawing or reprove Theorem 1.4.

[dual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar/Duality.lean#L65-L74
[boundary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Definitions.lean#L91-L101
[orientation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Definitions.lean#L67-L89
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar.lean#L59-L78
[odd]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar/OddCycles.lean#L42-L78
[floor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar.lean#L35-L57
[planar]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar.lean#L23-L33
