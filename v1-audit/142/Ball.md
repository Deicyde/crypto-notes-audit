# Note 142 · Does the unknot theorem require extra conditions on the spanning ball?

**Theorem 1.3 survives the broader PL reading.** The [paper][paper] asks whether the given two-sphere bounds a PL three-ball. The [formal predicate][knot] explicitly asks for a locally flat ball, including a half-space description near its boundary. Proving undecidability for that smaller class of positive answers would not by itself settle the broader test. We checked the missing direction on the actual negative outputs. Even if a PL spanning ball came with no charts at all, its boundary could not have the group required by the reduction.

## Check the two outputs separately

The [positive output][reduction] is the boundary of a three-cube inside a PL four-chart. The chart restricts to the whole closed three-cube of radius one half, so this gives an embedded PL ball. Lean also [straightens its corners][corners]. No extension of the chart to a homeomorphism of the entire four-sphere is needed.

For the negative output, suppose $K$ bounds a PL embedded three-ball $B$ in $S^4$. Subdivide so that the ball and its boundary are subcomplexes. Remove the finite set $F$ of vertices of the ball. Put

$$
X=S^4\setminus F,\qquad D=B\setminus F,\qquad L=K\setminus F.
$$

These sets meet the hypotheses of the [hypersurface lemma][cut].

1. $X$ and $D\setminus L$ are simply connected. They are a four-sphere and an open three-ball, respectively, with finitely many punctures. Restoring one point does not change the fundamental group by van Kampen, using a small ball with simply connected punctured intersection. Paths can detour around each point. The punctured two-sphere $L$ is path connected.
2. The pair is flat at every remaining point. For a point in the relative interior of a positive-dimensional simplex, the local model is the product of its open cell with the cone on the link pair. In a tetrahedron this is a hyperplane. For a triangle the link in the ambient space is a circle, with either two points or one point marked by the ball. For an edge the link is a two-sphere containing a polygonal circle or arc. The circle straightens by the [two-dimensional PL Schönflies theorem in Daverman and Venema, Theorem 0.11.2][plane]. A polygonal arc can be completed to such a circle by a parallel return path in a narrow strip, then carried to a semicircle by reparametrizing the circle and extending over both disks by coning. These models give hyperplanes or half-hyperplanes with their edges, hence the required [arbitrarily small flat neighborhoods][near]. In the unit chart take the threshold $c=0$ on the boundary and $c=-2$ in the interior. Off $D$, which is closed in $X$, take a disjoint chart and $c=2$. No assertion about the links of the removed vertices is used.
3. The lemma makes the group of $X\setminus L$ cyclic. The full complement $S^4\setminus K$ restores just the vertices of $B$ outside $K$. The same small-ball argument gives an isomorphism on fundamental groups. The punctured complement is [path connected][paths], and restoring those points preserves this, so the choice of base point makes no difference.

This contradicts the [embedded free group on two generators][free] in the negative case. Thus an algorithm testing **any embedded PL ball** on the promised inputs would decide the original word problem. This argument only needs the two answers to agree on the reduction outputs. It does not assume a general equivalence between the two definitions of a spanning ball.

## Are the inputs genuine subdivisions?

The [placement test][knot] asks for a linear map bijective from the realization onto the simplex boundary. Injectivity forces affine independence on each face and makes intersections of images exactly the images of common faces. Each face barycenter maps to a point of the boundary with some coordinate zero. Nonnegativity forces that same coordinate to vanish at every vertex of the face. Thus every face lies in an original facet. Conversely, a point mapping to a target face can use only vertices lying in it, by the same zero-coordinate test. Hence this really is a subdivision. Ignoring the rational coordinates is computable, so a recognizer taking only the abstract pair would also work on the [constructed data][data].

## What was checked

[Punctured.lean](Punctured.lean) derives cyclicity of any surjective image of the punctured complement group and excludes an injective homomorphism from the free group on two generators. It assumes the geometric hypotheses above and the surjection. The link and puncture arguments, the placement check and the application to the paper are written mathematics. We did not verify the cited smooth knot equivalence or recompile the full recognition result.

We ran [the replay](replay.py) with Lean 4.34.1 and a cached Mathlib. It reads nine upstream source files with Git at the pinned commit and checks their bodies and the two audit lemmas in a single Lean file, replacing the local imports with their dependencies in order and closing sections between files. This avoided repeated Mathlib loads. We stopped the separate module build after the first two files and used this combined replay instead. The [output](Punctured.log) lists the inputs and axiom dependencies.

With the compatible Mathlib and its dependencies on `LEAN_PATH`, run this from the directory containing the replay.

~~~sh
python3 -B replay.py /path/to/crypto-notes | diff -u Punctured.log -
~~~

[paths]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homotopy/Hypersurface.lean#L97-L102
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/tex/intro.tex#L32-L36
[knot]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/Knots.lean#L24-L55
[reduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean#L127-L155
[corners]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/Balls.lean#L53-L85
[cut]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homotopy/Hypersurface.lean#L126-L135
[near]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homotopy/Hypersurface.lean#L311-L335
[plane]: https://webhomes.maths.ed.ac.uk/~v1ranick/papers/davenema.pdf#page=38
[free]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L97-L114
[data]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Triangulation/Knots.lean#L192-L228
