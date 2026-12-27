# Note 142 · Does four-sphere recognition depend on the input format?

**Theorem 1.1 and the recognition result survive [finding 6][finding].** At dimension zero the homology predicate asks twice for a single copy of $\mathbb Z$ in degree zero. A point passes and the two-point sphere fails. The reduction uses dimension four, and the recognition proof can discard the homology conclusion altogether. Even for graphs whose vertex, edge and colored clique counts depend only on word length, deciding whether their clique complexes are standard PL four-spheres remains impossible.

## What the proof uses

* **Dimension.** The [input][complex] is a finite collection of faces, closed under subsets. Its [manifold condition][manifold] requires path connectedness, hence a point. Neither the empty collection nor the empty face alone can supply barycentric coordinates summing to one. The apparently infinite coordinate space [truncates to a finite one][finite]. Lean [proves the largest face has five vertices][dimension] and [identifies every vertex link with a PL three-sphere][links]. The target is the boundary of the **five**-simplex.
* **Encoding.** The [paper][paper] and [formal statement][statement] fix a finite presentation before choosing an algorithm. Its output on every word is a computable set of faces. The [machine encoding][codes] uses those faces alone. A [recognizer][decision] must halt on every promised input and [may diverge elsewhere][partial]. Composing with the reduction always supplies a promised input.
* **Separation.** For a trivial word the output is PL homeomorphic to the standard sphere. Otherwise its fundamental group contains a copy of the rank-two free group, precluding even homotopy equivalence. The [homology clause][homology] at four requires integral groups $\mathbb Z$ in degrees zero and four and zero elsewhere. Lean [derives it][derive] from a perfect fundamental group and Euler characteristic two in [Theorem 1.1][reduction]. The [general recognition proof][recognition] instead uses the connected-sum construction directly and distinguishes fundamental groups. Even the [separate argument using Theorem 1.1][separation] projects out just the two word cases.
* **Smooth meaning.** As [disclosed in the paper][scope], Lean tests for [some compatible smoothing][smooth]. The [round target][round] has one explicitly. The two cases above suffice without proving uniqueness of smoothings or distinguishing exotic homotopy spheres.

## Remove labels and equalize the face counts

Here is a written deduction from Theorem 1.1. Fix a presentation with undecidable word problem. Let $f_i$ count the $i$-simplices of a reduction output. Each [tetrahedron has two incident facets][walls]. Summing the Euler characteristics of the vertex links gives the second equation below. The last is the Euler characteristic of a homology four-sphere.

$$
2f_3=5f_4,\qquad 2f_1-3f_2+4f_3-5f_4=0,\qquad f_0-f_1+f_2-f_3+f_4=2.
$$

Thus $f_0,f_1$ determine all five counts. Insert a vertex in the interior of a four-simplex and cone off its boundary. This adds $(1,5)$ to $(f_0,f_1)$. Subdivide a tetrahedron instead, extending through its two incident facets. The new vertex joins its four vertices and both opposite vertices, adding $(1,6)$. Both operations preserve every old edge and the PL type, so they can be repeated.

In coordinates $a=6f_0-f_1$ and $b=f_1-5f_0$, the two operations increment just $a$ or just $b$, respectively. Given a length $m$, run the reduction on all words of length at most $m$. Take $h$ to be the maximum of 21 and all resulting $a,b$. This finite computation requires no word decisions. Raise both coordinates of every output to $h$. The boundary of the five-simplex starts at $(21,-15)$ and can be brought to the same counts. In every case,

$$
(f_0,f_1,f_2,f_3,f_4)=(2h,11h,24h+20,25h+30,10h+12).
$$

Make a graph with one vertex per nonempty face, colored by its size. Join two distinct faces when one contains the other. Cliques are exactly chains. Thus even after forgetting colors, taking the clique complex gives the barycentric subdivision, preserving the PL type. Labels can be removed by choosing the lexicographically first adjacency matrix over all permutations within ordered color classes. For colors $r_1<\cdots<r_k$ the number of cliques with those colors is

$$
f_{r_k-1}\prod_{i=1}^{k-1}\binom{r_{i+1}}{r_i},
$$

by choosing the largest face and descending. Thus the graph has $72h+62$ vertices and $816h+900$ edges. The latter count is $\sum_{r=1}^5(2^r-2)f_{r-1}$.

A recognizer on these graphs would decide each word by taking $m$ equal to its length. The construction needs no efficiency assumption. For every sufficiently large $m$ the batch contains both the empty word and a fixed nontrivial word, so identical counts occur on opposite answers. Undecidability concerns the family across sizes. Each single size is finite.

[Python check](profiles.py) · [Recorded output](profiles.log). Run `python3 profiles.py`. The checker performs both subdivisions on two standard sphere seeds, then enumerates all cliques at two values of $h$ and compares all 31 nonempty color patterns. This tests the arithmetic. The negative case follows from the reduction. No new Lean build was run.

[finding]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/FINDINGS.md#L18
[complex]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/Complexes.lean#L10-L24
[manifold]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/Complexes.lean#L65-L69
[finite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Triangulation/Realization.lean#L84-L92
[dimension]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Triangulation/Realization.lean#L157-L176
[links]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/Combinatorial.lean#L398-L401
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/tex/intro.tex#L9-L25
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L36-L49
[codes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Codes.lean#L16-L30
[decision]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L18-L28
[partial]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Partrec.lean#L16-L18
[homology]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/Complexes.lean#L38-L48
[derive]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homology/Sphere.lean#L159-L172
[reduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean#L56-L69
[recognition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean#L71-L106
[separation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/Separation.lean#L15-L25
[scope]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/tex/intro.tex#L44
[smooth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/Smooth.lean#L25-L37
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/Smoothing.lean#L167-L174
[walls]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homology/Walls.lean#L109-L114
