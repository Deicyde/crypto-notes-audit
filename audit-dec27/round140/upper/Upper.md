# Note 140 · A second way to choose queries in Theorem 9.1(c)

**The same AB queries suffice in at most min(A, B) rounds.** Every batch can have size at most max(A, B). This strengthens the [paper's B-round guarantee][paper] when A < B. The check confirms the [original formal claim][statement]. It identifies no error there.

The [original proof][proof] uses a certificate for an earlier function to reduce a degree bound on later functions. The same intersection works in reverse. Read the coordinates of one maximal monomial of a later function to shorten **every relevant earlier certificate**, regardless of the answers. This gives two trees.

| Coordinates queried at a node | Maximum batch size | Maximum rounds |
|---|---:|---:|
| One maximal monomial, restricted to the free coordinates | B | A |
| One certificate, restricted to the free coordinates | A | B |

[Upper.lean](Upper.lean) proves both rows on the actual [product space][product] and [query tree][tree] definitions. `two_trees` gives both choices. `minimum_rounds` chooses the shorter bound. `original` derives the unmodified proposition `SeparatingTreeForSubcubes`. The two constructions can give different trees.

## Why all the remaining certificates shrink

Work in the current subcube C. Say a function survives if it is nonzero somewhere in C. A **conflict** means there exist indices k < j such that aₖ and bⱼ both survive. The witnesses can be different inputs. Every conflict in a child was a conflict in its parent. Without a conflict there cannot be two active indices, because the smaller one's a and the larger one's b would survive. Choose the unique active index if it exists, and any permitted output otherwise.

Suppose a conflict remains. Take j to be the greatest index whose bⱼ survives, even if aⱼ vanishes. By the upstream [maximal monomial argument][mono], there is a set F of size at most B such that **from any input in C**, changing only coordinates of F can produce another input in C with bⱼ nonzero. In Lean, a nonzero value supplies the empty monomial, which extends to a maximal one. The [degree bound][degree] bounds its size. These arguments use mixed differences and include points to which a marginal assigns probability zero.

Consider any surviving aₖ with k < j and any x in C where aₖ(x) is nonzero. Let S be a certificate at x in the sense of the [support hypothesis][support]. From x choose the point y supplied by F. Ordered disjointness forces aₖ(y) = 0. Thus y must differ from x somewhere in S. This changed coordinate belongs to F and is free in C. This proves `intersection`.

Read Q = F ∩ free(C) in one round. For each conflict (k, i) that survives in a child, i ≤ j and so k < j. At **every** surviving point x for aₖ in that child, apply the argument to a certificate at this same point in the parent. The certificate remains valid and loses at least one free coordinate. We track the number of free coordinates in a witnessing original certificate for each such x. Initially this is at most A. After A steps a conflict would require a free coordinate in a certificate with none left. The greatest surviving b index can change at every step. No bound on certificates for an index with no later surviving b is needed.

## The other orientation and the cost

For the second row choose a certificate for the least index whose a survives. Read its free coordinates. For any conflict (i, j) still present in a child, every monomial of bⱼ there is also one in the parent and extends to a maximal one there. The chosen certificate meets that extension in a free coordinate, since the chosen index is at most i < j. The child monomial therefore has at most one fewer free coordinate than the previous **bound**. It need not itself contain the queried coordinate. This is the induction used in `read_certificate`, independently checking the [source construction][source] and its [cost step][cost].

The structural predicate `Batches w d t` caps each read node at w coordinates and each branch at d read nodes. `Batches.cost` counts the full batch at each node using the original query and round recursions. For the leaf condition, `read` uses the [original leaf identity][leaf] to pass both witnesses through the same branch. It never infers nonzero values at the queried input from activity on its leaf. The proof also covers A = 0 or B = 0, which [Lean permits][statement]. An initial conflict would then contradict the very first intersection, so no reads are needed.

## Replay

Run here with Lean 4.34.1, the pinned checkout and its Mathlib dependencies.

```sh
review="$PWD"
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake env sh "$review/replay.sh" "$SOURCE"
```

[The extractor](extract.py) copies the relevant declarations verbatim from the pinned files. It includes the [law structure][law], the [shared definition of degree][read], the [subcube][cube] and [answer update][answers], and the entire upstream maximal monomial proof after its module header. It changes imports and section boundaries. The original proof of the separating tree is omitted. No tree bound is taken as a premise. [The replay](replay.sh) rejects warnings and proof placeholders and compares the axiom reports to [the expected log](expected.log). See the [independent replay output](verified.log). This is an existence and query-count result. It gives no running-time estimate for finding the sets or constructing the tree.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/supports.tex#L5-L16
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Statements/DisjointSupports.lean#L55-L60
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/supports.tex#L22-L41
[product]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Definitions/ProductSpaces.lean#L18-L36
[tree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Definitions/ProductSpaces.lean#L94-L123
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/DisjointSupports/Monomials.lean#L51-L106
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Definitions/ProductSpaces.lean#L49-L54
[support]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Statements/DisjointSupports.lean#L25-L38
[source]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/DisjointSupports.lean#L97-L103
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/DisjointSupports/Trees.lean#L95-L114
[leaf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Basics/Trees.lean#L21-L23
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Definitions.lean#L17-L23
[read]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Degree.lean#L8-L20
[cube]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Basics/Subcubes.lean#L15-L18
[answers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/DisjointSupports/RunningTotals.lean#L20-L24
