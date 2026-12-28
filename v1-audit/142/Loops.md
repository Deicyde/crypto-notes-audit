# Note 142 · Can the undecidability disappear for actual polygonal loops?

**No. For one fixed knot, even loops along a fixed finite list of rational line segments have an undecidable null-homotopy problem.** These segments stay a positive distance from the knot. The question is whether the loop contracts anywhere in the complement. Confining a contraction to the edges would change the question.

The [paper][paper] and [Lean][claim] assert the existence of a single knot. The [group predicate][word] uses an unspecified finite generating tuple. The [proof][main] also supplies a [marking][mark], so the complement is path connected and changing the basepoint does not affect the result.

## A finite model from the actual face lists

Let $K$ be the ambient complex and $A$ the knot subcomplex. The [input][input] contains both face lists. Its placement is a continuous linear map on the [finite realization][realization] and is bijective there onto the standard four-sphere. Compactness gives a homeomorphism. Thus the geometric complement corresponds to $|K|\setminus|A|$.

Take one vertex for each **nonempty face of $K$ absent from $A$**, placed at its barycenter. Include a simplex for each strictly increasing chain of these faces. Call the result $D$. All placements are rational. Original vertices alone need not suffice.

In the barycentric subdivision of $K$, a point is in $|A|$ exactly when all positive coordinates refer to faces in $A$. Off $|A|$, set the coordinates indexed by faces in $A$ to zero and divide the others by their positive sum. Straight interpolation from the original point to this image stays in the same closed simplex and outside $|A|$. The formulas agree across faces and fix $D$ throughout. This gives a strong deformation retraction. The placed copy of $D$ is compact and disjoint from the compact knot, giving the asserted separation.

Choose a vertex as basepoint. Every based loop in $D$ deforms to an edge walk. Subdivide its parameter interval so the closed star of each parameter vertex maps into the open star of a chosen target vertex, fixing the endpoints. Compactness allows a sufficiently fine subdivision. On each interval the target vertices lie in the support simplex of every interior image point, so linear interpolation to the edge walk gives the homotopy.

After changing basepoint, choose one such walk per generator. Substitute the walks in reverse letter order because [Mathlib multiplies loops right to left][order], reversing each walk for an inverse. The resulting loop contracts exactly for identity words. Conversely, for each oriented edge attach tree paths out from and back to the basepoint. Choose a word for each resulting based loop. Concatenating these words in reverse traversal order gives the original loop class because successive tree paths cancel. Both substitutions use only fixed finite tables, as in the [rewriting lemma][rewrite]. Existence suffices for this one knot. There is no need to extract generators uniformly from arbitrary triangulations.

## A genuine knot where vertex deletion gives the wrong answer

Use the [boundary of the five-simplex][standard] with identity placement and knot the boundary of the tetrahedron $T=\{0,1,2,3\}$. It is precisely the standard two-sphere, but the filled face $T$ is absent from the knot. Deleting the four knot vertices leaves only the edge joining vertices 4 and 5.

Here is a check of [local flatness][input] with [the required PL charts][charts]. At any knot point let $I$ be its nonempty set of zero coordinates in $T$. Keep as coordinates the variations of all positive entries except one, and the differences in $I$ relative to a fixed entry of $I$. These are two parameters. The normal parameters are $x_4-\min_I x$ and $x_5-\min_I x$. To invert, set the reference entry to zero temporarily, reconstruct the differences and append the two normal parameters plus the minimum on $I$. Subtract the minimum of these $|I|+2$ entries from all of them. Restore the positive coordinates, using the sum-one condition for the last. On a sufficiently small open cube the positives stay positive. The maps are inverse there since some coordinate must vanish, and both maps are piecewise affine with finitely many pieces. Rescale to the unit cube. The knot is exactly the common zero set of the normal coordinates.

By contrast, the face poset defining $D$ retracts to the six nonempty proper unions of the blocks $T,\{4\},\{5\}$. Send a face to the union of all blocks it contains. This map is order preserving, fixes its image and shrinks each face. It gives a homotopy to the identity by triangulating each chain's prism with the image of a prefix followed by the original suffix, sharing the split index. Thus $D$ has the homotopy type of a circle. The naive edge is contractible. This example tests the encoding, and is separate from the undecidable witness.

[Python](loops.py) checks the prisms, a six-edge loop with integral cocycle value one, the mod-two first Betti numbers and 8,750 rational chart samples. Run `python3 -I -B loops.py | diff -u loops.log -` to reproduce the [log](loops.log). The general deductions are written arguments conditional on Theorem 1.4. No Lean rebuild was used.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/tex/intro.tex#L32-L42
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L116-L118
[word]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L23-L32
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean#L157-L180
[mark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homotopy/Marking.lean#L118-L128
[input]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/Knots.lean#L12-L44
[realization]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/Complexes.lean#L10-L21
[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homotopy/Marking.lean#L18-L23
[rewrite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Groups/Basic.lean#L99-L107
[standard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/Complexes.lean#L29-L34
[charts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/PiecewiseLinear.lean#L19-L40
