# Note 142 · Recognition at one marked point

**The neighbourhood condition matters in Corollary 7.4.** In a family of five-dimensional complexes used by the proof, deleting vertex zero from the underlying space always leaves a contractible space. Yet there is no algorithm to decide whether that very point admits a Euclidean chart, even if half-space charts are allowed. [The paper][paper] and [the formal proof][proof] both use the necessary local condition. We found no defect in this step.

## The comparison uses the actual reduction

For each fixed finite presentation, [Theorem 1.1][reduction] supplies a computable map that sends any word to a triangulated homology four-sphere. It is a standard piecewise linear sphere if the word is trivial. Otherwise its fundamental group contains a free group of rank two. The [Lean statement][theorem] uses a computable function on words and places both conclusions on that same output.

Form the [suspension][suspension] of this four-manifold by adding two cones with the original space as their common base. The two tips are the vertices numbered 0 and 1. The old vertices move up by two. A promised input here is the **face set alone** of a suspension of a triangulated homology four-sphere, with this numbering. The test does not receive the original word, a chart or a proof of the promise. It need only halt and be correct on promised inputs, as in [the source convention][decidable].

Write $o$ for the point at vertex zero and $U$ for the open star where its coordinate is positive. Below, puncturing means removing the point $o$ from the geometric realization. It does not mean dropping every face containing a vertex.

| Question on this promised family | Result |
|---|---|
| Does some neighbourhood of $o$ become simply connected after puncturing? | Always yes. The whole space works. |
| Does some neighbourhood contained in $U$ become simply connected after puncturing? | Undecidable |
| Are there arbitrarily small such neighbourhoods? | Undecidable |
| Does $o$ have a chart in five-dimensional Euclidean space? | Undecidable |
| Does $o$ have a chart in the five-dimensional half-space? | Undecidable |

[Direct.lean](Direct.lean) combines the five decidability results using the [original proof of Theorem 1.1][actual]. The half-space chart test does not prescribe the location of the marked point's image. In particular, the first question cannot replace the second or third in the argument. These Lean checks do not establish that the last four predicates agree on every promised input.

## Why the size of the neighbourhood matters

[Deletion.lean](Deletion.lean) gives a contraction of the complement of the tip, for any nonempty base. First lower the northern cone to the equator, leaving the entire southern cone fixed. If $a$ is the north coordinate, replace it by $(1-t)a$ and multiply the old coordinates by $(1-(1-t)a)/(1-a)$. The missing point is precisely where that denominator would vanish. Then contract the southern cone along straight segments to the south tip. [Outer.lean](Outer.lean) applies this contraction to every promised input and verifies that the constant yes algorithm suffices for the first question.

Inside the open star there is a different constraint. Let $V$ be any neighbourhood of the north tip contained in this star. Compactness puts a whole parallel copy of the equator inside $V$ at some positive distance down the cone. On the punctured neighbourhood, projection along the cone lines is continuous and recovers each point of this copy. [Shell.lean](Shell.lean) gives the two maps and proves that their composition on the equator is the identity. So if the punctured neighbourhood is simply connected, the equator is simply connected as well. This rules out the negative case of the reduction.

[Base.lean](Base.lean) and [Charts.lean](Charts.lean) isolate the argument at **one** point. A chart there pulls the [punctured neighbourhood property][local] back from its model space. In particular, choose the original neighbourhood to be the open star. This is why the proof can use a single sufficiently small ball or half-ball. No other charts are required in this direction.

[Promise.lean](Promise.lean) verifies the reduction on exactly the promised input type. On yes instances the suspension is a piecewise linear five-manifold and the chart tests pass. On no instances even one simply connected punctured neighbourhood in the star is impossible. A decider for any of the four harder questions would solve the word problem for the presentation supplied by the source's [Novikov–Boone theorem][nb]. The [original corollary][corollary] concerns global manifold recognition. Localizing it to vertex zero is an additional consequence of the proof.

## Replay

Use a clean source checkout at `a9d52cd52f439085d5bcb306a8c318cd258878e9`, Lean 4.34.1, Python 3.10 or later and absolute paths.

~~~sh
SOURCE=/path/to/crypto-notes
AUDIT=/path/to/crypto-notes-audit
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
HERE="$AUDIT/audit-dec27/pole142"
lake build $(python3 -I -B "$HERE/bundle.py" "$SOURCE" imports)
GROUPS_OUT=$(mktemp -d)
lake env sh "$HERE/build.sh" "$SOURCE" "$GROUPS_OUT" >"$GROUPS_OUT.log"
diff -u "$HERE/build.log" "$GROUPS_OUT.log"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; sh "$2/replay.sh" "$3"' sh "$GROUPS_OUT" "$HERE" "$SOURCE"
~~~

[bundle.py](bundle.py) reads the exact Git objects at the pin. The [dependency build](build.sh) checks 67 source files in [six groups](build.log) above the ordinary imported modules. It moves imports to the group header and gives each file its own section, leaving declarations unchanged. This changes the import boundaries and can change which earlier declarations are visible. As in the source dependency build we turn off style linters for the grouped originals. The last group includes the proof of Theorem 1.1.

After checking the seven comparison files separately, we used the [runner](replay.sh) to compile all seven proof bodies together in a fresh directory against these dependencies. It moves their external imports to the top and puts each file in a separate section. It rejects proof placeholders, treats warnings as errors and compares the [expected axiom reports](expected.log) with the [fresh run](verified.log). The final check includes the original reduction and the combined result without an assumed reduction.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/tex/manifolds.tex#L102-L108
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/Suspension.lean#L200-L253
[reduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/tex/intro.tex#L11-L19
[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L36-L42
[suspension]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/Suspension.lean#L57-L104
[decidable]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L18-L22
[actual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean#L60-L78
[local]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homotopy/Punctured.lean#L12-L46
[nb]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/NovikovBoone.lean#L7-L12
[corollary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L82-L93
