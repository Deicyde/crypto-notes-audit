# Note 142 · Does the fixed knot keep its group on passing to the sphere?

**Yes. The knot can even be placed strictly inside one original facet of the boundary of the 5-simplex.** The [paper's Theorem 1.4][paper] and [Lean statement][claim] need one knot with the given abstract group property. The direction of a meridian matters if one also wants to specify the group element it represents. We checked that direction separately.

## From a tube to a subdivision

[The construction][build] gives a [framed sphere][tube] in four-space. The core is compact. An open ball containing it need not contain the original tube, but [a smaller uniform positive tube radius works][shrink]. In product coordinates the core is a sphere times zero. The [local chart proof][flat] straightens its first factor even at corners of the cube and retains both normal coordinates. Thus the [actual local-flatness test][pair] holds at all points.

Here is a direct alternative to the [chart used for placement][place]. Choose a positive integer $r$ with the core inside the open cube of radius $r$. For $u=x/r$ use the six barycentric coordinates

$$
\chi(x)=\tfrac1{25}(5+u_1,5+u_2,5+u_3,5+u_4,5-\textstyle\sum_i u_i,0).
$$

On the closed cube all five leading coordinates are at least $1/25$. They sum to one and the first four recover $u$. The open cube therefore maps onto an open subset of the sphere contained in one facet. This map has rational affine data. The [simultaneous triangulation][pairing] places the image of the core exactly as a subcomplex. The resulting linear bijection on realizations gives a genuine subdivision. The image of each simplex's barycenter has a zero among its first six coordinates. Nonnegativity forces every vertex of that simplex to share this zero, so the simplex lies in an original face. See the [formal subdivision check][subdivision].

## Why the outside adds no relations

Take a smaller closed cube containing the core in its interior. The two open pieces are the chart with the core removed and the exterior of the smaller closed cube. Their intersection is a shell homotopy equivalent to $S^3$. First restore the core. The chart and shell are simply connected, so the exterior has the fundamental group of the ambient space by van Kampen. Removing the core then gives the free product of that group with the group inside the chart. The shell is connected, and path connectedness of the exterior follows by splitting the unpunctured ambient space. For the inside it follows by [restricting the original complement][restrict], whose [marking][mark] supplies paths between all pairs of points. In four-space and on the standard 4-sphere the ambient group is trivial. This compares the two complements without identifying the whole exterior with a single point at infinity. The [final transfer][transfer] gives an [isomorphism at every basepoint][iso].

## A sign that cannot be ignored for a marked knot

The [meridian][meridian] reads as $\mu$ up to conjugacy under path holonomy. The [free product construction][local] sends loops inside the chart to the second factor. Taking the first factor trivial preserves those readings, including the small circles in the restricted tube. However, [Mathlib's loop product][sign] uses the reverse order, so the induced group isomorphism sends the loop class to a conjugate of $\mu^{-1}$.

These two elements are **never conjugate in the groups constructed here**. In the [induction defining the groups][groups], each block abelianizes to $\mathbb Z$ with both letters mapping to one. The braid relation identifies the letters and the other relation imposes no further constraint. At a join, the word $c$ has abelianized coordinates $(a,0)$ because its projection to the second group is trivial. The only added relation is $(-a,1)$, so the quotient of $\mathbb Z^2$ is again infinite cyclic with the first meridian mapping to one. The two orientations therefore have images $1$ and $-1$.

Swapping the two normal coordinates reverses the [square loop][circle] and fixes its starting point. It changes neither the core nor the complement. This recovers either choice of meridian direction if desired. [The final proof][end] discards that choice. It does not require the [additional claim about the Gluck twist][gluck] in Proposition 7.2.

[Python](marked.py) checks the chart on all 16 vertices and the reversal on all six intervals of a common affine partition. Affinity extends these checks throughout the cube and the parameter interval. Run `python3 -I -B marked.py | diff -u marked.log -` for the [transcript](marked.log). The group and topology arguments are written checks of the cited proofs. The [Lean replay](Alphabets.md) includes the marking isomorphism. It does not recheck the entire geometric construction.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/tex/intro.tex#L32-L42
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L116-L118
[build]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Constructions/Knots.lean#L83-L92
[tube]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Tubes/Defs.lean#L30-L43
[shrink]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Tubes/Basic.lean#L187-L204
[flat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Triangulation/Knots.lean#L76-L130
[pair]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/Knots.lean#L28-L44
[place]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Triangulation/Knots.lean#L192-L228
[pairing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Triangulation/Knots.lean#L55-L70
[subdivision]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Sanity.lean#L78-L103
[local]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homotopy/LocalKnot.lean#L68-L111
[mark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homotopy/Defs.lean#L24-L39
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Triangulation/FundamentalGroup.lean#L28-L37
[meridian]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Tubes/Defs.lean#L52-L61
[sign]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homotopy/Marking.lean#L18-L23
[groups]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Groups/Defs.lean#L27-L41
[circle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homotopy/Defs.lean#L45-L50
[end]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean#L157-L180
[gluck]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/tex/manifolds.tex#L28-L44
[restrict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homotopy/LocalKnot.lean#L27-L46
[iso]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homotopy/Marking.lean#L118-L131
