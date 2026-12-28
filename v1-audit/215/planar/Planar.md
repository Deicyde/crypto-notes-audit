# Note 215 · Can a disconnected branch invalidate the planar corollary?

**The corollary survives.** On a single drawing of a seven-cycle, the proof can assign one vertex five disconnected pieces of a grid, then six, seven and arbitrarily many as the mesh shrinks. The selected edges always attach to the one piece containing that vertex’s root. Lean checked that discarding every other piece keeps all the selected edges, all the roots and the final theorem.

The [paper][paper] and [formal conclusion][statement] require a map sending neighbors to neighbors in the cycle of length $2k+1$, for every $k\ge1$ and every finite planar simple graph with odd girth at least $4k+3$. The conclusion includes disconnected graphs and isolated vertices. Neither proof needs to assume that an odd cycle exists.

## What can actually go wrong?

The [formal minor][minor] requires paths inside a branch from its root to each selected edge end. The definition permits extra disconnected pieces. For an isolated vertex it even permits an empty set and a root outside that set. Two isolated vertices therefore fit the formal definition in a one-vertex grid. They cannot be an ordinary graph minor of that grid.

The second example concerns the abstract definition. The first occurs in the [drawing construction][construction] itself. In [Drawing.md](Drawing.md), the middle third of one arc repeatedly dips into the row occupied by the far endpoint’s star. Assigning that row to the far endpoint cuts the remaining pixels apart. With mesh $1/256$ the five pieces occupy columns 11–12, 21–26, 41–54, 81–110 and 127–256 after translation. Only the last one meets the near endpoint’s star. It contains [480 of the 570 assigned grid points](pixels.log). The example uses admissible choices of the proof’s bounds and mesh. It makes no claim about every possible choice of those witnesses.

The [duality argument][dual] only needs equality of potential values along the paths to the selected ends. For a second check we strengthened the output of the grid construction in Lean.

1. Require each root to lie in its star in the abstract link lemma. For an actual drawing, apply the [pixel lemma][pixel] to the constant path at the vertex, even for an isolate.
2. Use [Branches.lean](Branches.lean) to keep exactly the points reachable from the root inside the old branch. Every prefix of a witnessing walk stays in this smaller set. The edge assignment and root function are unchanged.
3. Pass the resulting connected, nonempty branches to the original duality proof. The stronger grid conclusion needs no new assumption on the input graph.

Thus the distinction affects the meaning of an intermediate certificate. It cannot invalidate the planar conclusion. The source never asserts that every point it assigns to a branch is reachable.

## A second proof of the same endpoint

The [original proof][proof] uses the strict bound in Theorem 1.4 and rounds a real potential. We removed its potential lemma and changed both steps.

* [Endpoint.lean](Endpoint.lean) specializes the [induction][induction] directly to $t=2k+1$ and $\lambda=4k+3$. For a subset of size $s$ the required inequality has slack $\lambda s/2-t(s-1)=s/2+2k+1$. The resulting parameter is exactly $2t/(t-1)=2+1/k$. This bypasses the strict finite bound.
* [Transfer.lean](Transfer.lean) proves an equivalence for integers $q>0$ and $p\ge2q$. Given a loopless graph and a dual in the source’s sense, a circular $p/q$-flow on the dual exists exactly when the original graph admits integer labels whose absolute differences across edges lie in $[q,p-q]$. Scale the flow by $q$ and use [Lemma 4.1][round] to round while keeping the boundary zero. Each signed interval has integer endpoints, so no edge changes sign. Duality gives a real potential with these **integer** differences. Taking floors now preserves every difference exactly. Conversely divide the integer labels by $q$ and apply duality.
* [Labels.lean](Labels.lean) proves that for $p=2k+1$, $q=k$ these labels exist exactly when the graph maps to the required cycle. Double the labels modulo $2k+1$ in one direction. In the other, multiply the cycle labels by $k$ and take least nonnegative representatives. Composing with the original orientation equivalence also gives equivalence to a modulo-$(2k+1)$ orientation of the dual. This last equivalence is checked separately.

Both proofs depend on the grid dual, the odd-cut implication and the underlying flow induction. The alternate proof checks two possible points of failure without independently establishing all of that shared machinery.

## Independent tests of the assumptions

[Dual.md](Dual.md) derives the exact correspondence between shortest odd cycles and minimum odd cuts on the same edge set. It also explains why counting endpoint orientations loses a factor of two per dual loop. A disconnected example at the stated girth has 9,324 orientations, 18,648 signed flows and 503,496 maps to the triangle.

[Rounding.md](Rounding.md) tests the weaker, conjectured girth $4k+1$. The strict flow bound still gives a map if every simple cycle has length at most $10k+2$. At length $10k+3$ the directions of a specific feasible flow can prevent every order-preserving correction. A regular planar dual also realizes the [previously numerical obstruction](../../../proof-scope/Odd215.md). Both families have direct maps with different directions. Neither is a counterexample to the conjecture or the stated result.

## Reproduction and limits

Run `sh replay.sh /absolute/path/to/crypto-notes` with Lean 4.34.1 available through elan and an absolute `LEAN_PATH` for the matching compiled Mathlib and its dependencies. The checkout must contain the pinned commit. [replay.sh](replay.sh) builds in a temporary directory and compares both Lean transcripts and the three main Python logs. The additional two-dimensional enumeration runs separately with `python3 -I -B pixels.py`. [collect.py](collect.py) reads 48 pinned Lean files in import order, grouping bodies into sections. The first 45 are shared. The alternate version changes the grid and endpoint files and keeps the intervening odd-cycle file unchanged. This is a grouped replay of the corollary’s imports. It does not build every project target.

[Trace.lean](Trace.lean) traverses declaration values within the CircularFlows namespace and prints selected dependencies. The counts below refer to the listed names reached, excluding each root. They are not total declaration counts.

| Transcript | Planar corollary | Planar duality | Strict odd-cut theorem | Axiom reports |
| --- | ---: | ---: | ---: | ---: |
| [Original](Original.log) | 23 | 8 | 9 | 25 |
| [Revised](Revised.log) | 29 | 9 | 9 | 33 |

All axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The revised environment excludes `homomorphism_of_potential`. The strict theorem remains available but disappears from the revised corollary’s dependencies. Both transcripts print the same final proposition. The drawing, counting and weaker-girth examples are written arguments with finite checks. The Lean replay covers the general trimming result, the strengthened construction, the equivalences and the two proofs of the stated corollary.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intro.tex#L84-L91
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Statements.lean#L106-L110
[minor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar/Duality.lean#L55-L63
[construction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar/GridMinor.lean#L16-L47
[dual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar/Duality.lean#L79-L101
[pixel]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar/Pixels.lean#L61-L92
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar.lean#L59-L78
[induction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/OddCuts.lean#L16-L46
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Rounding/Lemmas.lean#L16-L31
