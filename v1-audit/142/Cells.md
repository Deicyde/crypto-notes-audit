# Note 142 · Can the real affine witnesses hide the answer?

**Every output of Theorem 1.1 admits a bijection to the standard sphere using at most $432j+62$ rational affine formulas, where $j$ counts its faces.** The same bound holds for its inverse. On every negative output such a bijection must be discontinuous. [Lean’s definition][pl] rules it out. We checked that it gives exactly ordinary PL equivalence, including when some affine formulas agree on whole faces.

For continuous bijections **no algorithm halting on both branches can bound even the number of distinct forward formulas per original simplex** needed on positive outputs. This remains true with arbitrary real coefficients and with explicit rational certificates of the manifold promise at every vertex.

## Why a short bijection always exists

Use the [same two subdivisions as in the face-count check](README.md#remove-labels-and-equalize-the-face-counts), with rational barycenters. For one output with $v$ vertices and $e$ edges put $h=\max(21,6v-e,e-5v)\le6j$. Subdivide the output and the boundary of the 5-simplex to the same profile. Each has $72h+62$ nonempty faces. Match faces arbitrarily within each dimension and match their vertices in order. Apply each resulting affine map **only on the relative interior** of its face. The relative interiors partition each space, so this is a bijection. Each map extends to an ambient rational affine formula by solving the rational linear equations for its values on affinely independent points. The reverse matching gives its inverse.

On the [negative branch][main] the fundamental group contains a free group of rank two. A continuous bijection would be a homeomorphism by compactness and would make this group trivial. So at least one lower-dimensional face must receive conflicting values from the adjacent formulas extended to it.

## Do the formal pieces force ordinary PL equivalence?

Yes. [Truncate to the finitely many coordinates][finite]. Even an algebraically specified affine functional on the infinite product now restricts to a continuous affine functional. The [formal pieces][pl] are closed after restriction and their formulas agree on overlaps, since they all give the same function there. A finite closed cover thus gives continuity, even along the seams.

More generally, suppose a continuous bijection uses at most $b$ formulas per original simplex, with no restriction on where it picks each formula. Extend all formulas to ambient affine maps and collect them in one list. Cut every source simplex by the same hyperplanes on which any one coordinate of any two formulas agrees. Include lower-dimensional cells. On each relatively open cell, two formulas either agree throughout or differ everywhere as vectors. Fix the formula selected at one point. Its coincidence set with the map is relatively closed. Its complement in the cell is the finite union of the closed coincidence sets for the other, inequivalent formulas. By convexity the cell is connected. That formula therefore works on the entire cell, and by continuity on its closure.

Triangulate these closed cells compatibly by coning from interior points in increasing dimension. The bijection takes the resulting simplices affinely onto simplices meeting in exactly their common faces. Each image lies in an original target simplex. Indeed, any coordinate vanishing at the image barycenter vanishes at every image vertex by nonnegativity. Thus both spaces have isomorphic subdivisions. Conversely such subdivisions give the formal witnesses in both directions by extending each simplex map affinely and using the closed simplices as pieces in finite coordinates. Pull the pieces back by coordinate truncation to use the original ambient space.

## Can a machine receive the local charts?

The [vertex-link equivalence][links] now has a finite certificate. For each vertex exhibit isomorphic subdivisions of its link and the standard three-sphere. The subdivision coordinates on both sides can be made rational independently. Here are details for the [perturbation used in the paper][rational].

Move each subdivision vertex slightly within the relative interior of its smallest original face, and interpolate on each small simplex. This preserves the support of every point in barycentric coordinates. Choose the motions so small that the displacement has Lipschitz constant below one on each small simplex. This is possible by continuous dependence of each affine linear part on the finitely many moved vertices. Splitting line segments at cell boundaries gives the same bound on each original simplex. The map is injective there, and support preservation makes it globally injective. The perturbed map also covers each original simplex. Missing an interior point of a positive-dimensional simplex would allow radial projection from that point to extend a boundary map homotopic to the identity by straight lines. This contradicts the nonzero map on reduced boundary homology. Vertices are fixed. Applying the argument to every face proves coverage.

Enumerate these rational certificates and check each proposed subdivision by linear inequalities for containment, coverage and intersections, with affine independence checked separately. This search halts on **both** branches. Thus supplying local certificates cannot block the [word-problem reduction][reduction].

## Why even a bound on the number of formulas would decide the word problem

Given $b$, existence of a continuous bijection using at most $b$ formulas per simplex is decidable. Take $b$ unknown affine formulas for each nonempty simplex, repeating formulas if necessary. On each simplex enumerate each sign pattern of its pairwise coordinate differences and choose a formula from its list for that pattern. This is a finite disjunction, including zero signs. The resulting graph relation is a finite union specified by polynomial equalities and inequalities in the real coefficients and coordinates. Require that it defines a single-valued bijection and impose the usual epsilon-delta continuity condition on that graph. All these conditions use only real quantifiers. [Real quantifier elimination, Theorem 2][qe], decides the sentence. The connected-cell argument applied separately to each simplex and its own list proves completeness of this finite search. No bound on the original selection regions or inverse is needed.

Fix a presentation with undecidable word problem. Suppose an algorithm halting on all its reduction outputs, even with the link certificates, could return a sufficient bound on every positive case. Compute the bound and run the decision test. [Theorem 1.1][statement] forces acceptance on trivial words and excludes every continuous bijection on nontrivial words. This contradicts undecidability. The argument imposes no requirement on the number returned on negative cases.

## Verification

[Cells.lean](Cells.lean) proves the connected-cell and closed-cover arguments given the coincidence and compatibility hypotheses. [seams.py](seams.py) tests the open-face matching on two standard sphere triangulations. At $h=21$, **4,887 of 5,364** immediate face inclusions give inconsistent affine restrictions. This checks a particular matching. The obstruction for all matchings on negative outputs is the fundamental group argument. The remaining deductions are written proofs. We did not run quantifier elimination or rebuild the upstream library.

Use Python 3.10 or newer and Lean 4.34.1 with Mathlib on LEAN_PATH. Compare with [seams.log](seams.log) and [Cells.log](Cells.log).

~~~sh
python3 -B seams.py | diff -u seams.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Cells.lean | diff -u Cells.log -
~~~

[pl]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/PiecewiseLinear.lean#L19-L32
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean#L56-L69
[finite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Triangulation/Realization.lean#L35-L43
[links]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/Combinatorial.lean#L378-L401
[rational]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/tex/manifolds.tex#L74-L82
[reduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/Separation.lean#L15-L25
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L36-L49
[qe]: https://logic.kastel.kit.edu/ap/pub/rwv.pdf#page=7
