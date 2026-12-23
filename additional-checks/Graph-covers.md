# Note 195 · Two limits of the graph statements

## A connected cover outside the formal ring bound

The [paper's grid example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/idea.tex#L3-L14) assigns each row and column a polynomial. A solution makes them agree at every crossing. A cover replaces each line by several copies, or sheets. Each crossing specifies how copies of one line match copies of the other. The paper says that after unwinding the grid into an n-sheet ring, **every further cover** has at most 1,024/n independent solutions per sheet.

The [comment for RingExample](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L139-L147) repeats that wording. Its final quantifier requires the subgroup N to be normal in H, the fundamental group of the original grid. This means the composite cover has to be regular over the original grid. Regularity of each stage by itself does not give that guarantee.

### A 4,096-sheet example

Start with n = 2,048. Double each ring sheet. Label a sheet (i,b), where i is taken modulo n and b is 0 or 1. There are 63² = 3,969 [free rectangle generators](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L93-L97). Label the 64 field elements from 0 to 63, preserving zero, and choose A = {1,…,32}. Only membership and equality matter here.

| Generator | Movement of a sheet |
|---|---|
| Both coordinates in A | t advances i by 1 and leaves b unchanged. |
| The generator (33,33) | s flips b only when i = 1. |
| Every remaining generator | Leave both coordinates unchanged. |

These are permutations. Since the generators are free, they specify an action. Concretely the edges with either coordinate zero form a spanning tree of the grid graph. Give them identity matchings and use the listed permutations on the remaining edges. Forgetting b recovers exactly the prescribed [rectangle](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L13-L17) winding. Every sheet is reachable by walking around the ring and flipping at position 1. Thus the cover is connected.

Let K be the kernel of the winding map and N the stabilizer of (0,0). K has index 2,048 in H. Its orbit of (0,0) is precisely the two sheets over 0, so N has index two in K and is normal there. But s fixes (0,0), whereas moving forward, applying s and moving back sends (0,0) to (0,1). A conjugate of s therefore lies outside N. **N is not normal in H.** The formal statement cannot be applied directly to this cover.

The [definition of normalized nullity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L19-L32) uses a quotient group. The [normality assumption](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Ring.lean#L26-L31) carries through the [bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Ring.lean#L76-L80) and the [published example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example.lean#L25-L37). The paper also [specializes to normal subgroups](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L19-L23) in the later algebraic proof. The [authors identify Section 2 as explanatory](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/README.md#L57-L60) and list several omissions there.

**The example supports the numerical bound.** A lifted 32 × 32 block has 2,048 crossings. If a solution vanishes there, each incident line copy has 32 distinct zeros, more than its degree bound of 16. Vanishing then propagates through adjacent blocks around the ring. Restriction to that block is injective, giving at most 2,048 independent solutions, or 1/2 per sheet. This is a mathematical argument. The [permutation test](note195_ring.py) checks connectivity, projection and the failure of normality for n = 2, 3 and 2,048. It does not compute the dimension. [Saved output](note195_ring.log).

A precise comment could limit the result to finite further covers regular over the original grid. A statement covering arbitrary connected further covers could use transitive permutation actions on sheets. The main result about normal chains is unaffected.

## A label on a missing edge changes boundedness

The [weighted graph description](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Graphs.lean#L51-L74) says integers assigned to nonedges play no part. Rooted comparisons and the rank matrix look only at adjacent vertices. The boundedness condition, however, checks every ordered pair.

Take the same path a—b—c at every step n. Give both edges weight 1. Compare two completions of the labels.

| Label location | First sequence | Second sequence |
|---|---:|---:|
| Existing edges | 1 | 1 |
| Diagonal | 0 | 0 |
| Missing pair a,c in either order | 0 | n |

All rooted neighborhoods agree at every radius. Both matrices have rows (0,1,0), (1,0,1), (0,1,0) and hence rank two over any prime field. Yet only the first sequence satisfies the all-pairs bound. For any proposed bound C in the second, choose n greater than C.

The [standalone Lean model](Note195.lean) proves equality on actual edges and equality of the matrices entry by entry. It proves the edge bound for both sequences and failure of the all-pairs bound for the second. [Lean output](Note195.log).

The [existence result](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L56-L61) remains intact. The [actual construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Main.lean#L61-L69) supplies the stronger bound. To make the general definition insensitive to unused data, restrict the bound to adjacent vertices or require zero labels off the edges.

[Run the checks](README.md)
