# Note 115 · Which layer of a brickwork circuit runs first?

**The reversed list in the depth certificate preserves the execution order.** In the [paper][paper], the gates start at wires $1,\ldots,n-2$. The three layers take starts congruent to 1, 2 and 0 modulo 3, in that order. Lean [numbers the wires from zero][wires] and [uses residues 0, 1, 2][layers]. The shift by one matches all three layers.

The [depth certificate][cert] lists the layers in the order $c,b,a$ even though the first layer is $a$. Its [definition][product] asks for a product of permutations. In [inSequence][order] each later permutation multiplies the earlier one on the left. Thus $cba$ acts by $a$ first. The [flattening proof][flat] lists the starts in execution order and verifies there are no omissions or duplicates.

Order matters even at five wires. Let the sole gate in each layer swap the first two wires of its triple. Starting at 10000, execution in paper order gives 00010. Execution in the other direction gives 01000. The two orders need not agree on a fixed gate selection.

For $n\ge3$, put $m=n-2=3q+r$ with $0\le r<3$. Layer $j$ in zero-based numbering contains $q+1$ gates for $j<r$ and $q$ otherwise. Two distinct starts in the same layer are at least three positions apart, so their triples are disjoint. For $n\ge5$ the first three triples share wire 3 in paper numbering. Three slots are necessary to schedule this list of triples without sharing a wire. That statement concerns the schedule. An individual permutation, such as the identity, can have a shorter realization.

The arithmetic check verifies disjointness and index conversion for arbitrary valid starts. The finite check compares the two schedules through 512 wires and evaluates the five-wire example.

Run `lean +leanprover/lean4:v4.34.1 Layers.lean` here for the [standalone check](Layers.lean) and compare the [axiom reports](Layers.log). Run `python3 -B check.py` here for the [independent check](check.py) and compare the [output](check.log). This check concerns only the combinatorial statement above. We read the source without rebuilding the upstream project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000115-reversible-circuits-spectral-gap/tex/layouts.tex#L4-L10
[wires]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000115-reversible-circuits-spectral-gap/lean/ReversibleCircuits/Definitions.lean#L53-L56
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000115-reversible-circuits-spectral-gap/lean/ReversibleCircuits/Definitions.lean#L96-L102
[cert]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000115-reversible-circuits-spectral-gap/lean/ReversibleCircuits/Comparison.lean#L122-L148
[product]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000115-reversible-circuits-spectral-gap/lean/ReversibleCircuits/Comparison.lean#L14-L21
[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000115-reversible-circuits-spectral-gap/lean/ReversibleCircuits/Definitions.lean#L77-L79
[flat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000115-reversible-circuits-spectral-gap/lean/ReversibleCircuits/Gates.lean#L237-L250
