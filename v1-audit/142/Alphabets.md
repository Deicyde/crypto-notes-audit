# Note 142 · Could a different choice of generators undo Theorem 1.4?

**No.** The [paper][paper] asserts that one knot has a group with an unsolvable word problem. The [formal statement][claim] chooses one point outside the knot, and the [group predicate][predicate] chooses one list of generators. We checked the stronger reading. For the same knot, at **every** point in its complement and for **every** finite generating list, no algorithm can always tell whether a word represents the identity. We found no gap in these choices. Our Lean derivation uses two inputs from the paper's development, identified below.

## What the order of choices rules out

A different knot for every word would not prove this theorem. Nor would a substitution that had to decide which words were trivial before spelling them. Here is what the [Lean proof](Alphabets.lean) checks.

1. **Fix the group first.** For any finite presentation, `audit_fixed` chooses one group assembled from the [blocks][blocks] and one distinguished element. Only then does it quantify over generating lists. For each such list it produces one primitive recursive substitution that works for every input word. It checks both directions of the identity test. On every negative input the resulting element and the distinguished element even generate a free group of rank two. This uses the actual [Proposition 4.3][proposition], including the model for the negative case.
2. **Change the alphabet.** For each signed letter, choose once a word representing its value in the new generators. There are finitely many choices. The substitution then only reads a table, reverses words, flips signs and concatenates. These operations do not require deciding equality in the group. A decision algorithm for the new words would work on the old ones by substitution. The proof in `audit_tuple_iff` keeps finite generation explicit. Otherwise the statement about all finite generating lists could hold vacuously.
3. **Check that such lists exist.** The [original proof][main] obtains finite generation from the geometry of the complement. Independently, `audit_domino_fg` proves it by induction. Each block has two generators. At a join the images of the two finite generating sets together generate the quotient. This also covers the case where the images coincide.
4. **Fix the knot before the basepoint.** The marking supplies a point of the complement and [an isomorphism at each point][iso]. The theorem `audit_all` uses the same knot for all of them. Finally `audit_original` derives the exact upstream proposition by choosing a point and returning to the existential formulation.

The finite table may depend on the generators. No uniform algorithm to find spellings from arbitrary descriptions of group elements is claimed or needed. This argument replaces the [upstream rewriting][rewrite] and [decidability transfer][transfer] with direct proofs about primitive recursive functions and computable predicates.

## What the replay assumes

* `AuditSource` says that some finite presentation has an undecidable word problem. The upstream [Novikov–Boone theorem][nb] states this in machine terminology. The [equivalence with computable predicates][iff] translates it.
* `AuditRealize` says that each group assembled from the blocks admits a marking of the complement of a two-knot. Upstream this follows from [the construction of the knot][realize] and [its placement in the sphere][main].

These are explicit hypotheses of our final two results. We checked the interfaces in the source. We did not recompile the two full derivations. The generator equivalence, finite generation and fixed substitution do not assume either one.

For separate checks see [the common model for several words](Fixed.md), [placement and meridian orientation](Marked.md) and [the passage to polygonal loops](Loops.md). The last check gives an example where simply discarding the vertices on the knot loses the fundamental group. The theorem does not use that shortcut.

## Reproduce the checks

Run `sh replay.sh /path/to/crypto-notes` here with an absolute `LEAN_PATH` for the pinned Mathlib dependencies and Lean 4.34.1. The [script](replay.sh) compares the compiler output and three finite checks with their transcripts. The [extractor](knots.py) reads the pinned Git objects. It combines 35 full module bodies with selected sections of [Groups/Basic.lean][basic] and the portion of [KnotGroup.lean][proposition] ending at Proposition 4.3. It replaces the imports with one Mathlib import and scopes each body separately. This checks the selected declarations together, without testing every original module boundary.

The [Lean transcript](Alphabets.log) lists 15 required dependencies reached through proof or definition bodies from `audit_original`, skipping imported Mathlib declarations. The ten axiom reports check for unexpected axioms. They do not discharge the two explicit hypotheses. The initial run reused a cached Mathlib import. We then ran the replay script with a normal Mathlib import and reproduced all four transcripts byte for byte.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/tex/intro.tex#L38-L44
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L116-L118
[predicate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L30-L32
[blocks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Groups/Defs.lean#L27-L41
[proposition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/KnotGroup.lean#L18-L44
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean#L157-L180
[iso]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homotopy/Marking.lean#L118-L131
[rewrite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Groups/Basic.lean#L99-L108
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Groups/Basic.lean#L149-L165
[nb]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/NovikovBoone.lean#L9-L13
[iff]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/Partrec.lean#L46-L48
[realize]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Constructions/Knots.lean#L83-L93
[basic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Groups/Basic.lean#L1-L190
