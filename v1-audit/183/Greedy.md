# Finding 94 · The two colorings in Note 183 separate on actual batches

**Construction difference. Both main theorems survive.** The [paper’s greedy coloring][paper] separates points that differ in too few coordinates. The [Lean construction][near] separates points whose squared Euclidean distance is too small. Moving two units along a single axis distinguishes the tests. It changes which pairs can be batched together, even if we insist on running the greedy procedure in the proof.

Take the [schoolbook setting][school] $\delta=1/2$ and [one vertex per endpoint][algorithm], with $n=256^5-1$ vertices. **Every ordering for the first-fit loop displayed in the Lean proof and every permitted embedding produce at least 60,687 distinct nonempty batches** that contain a pair of first endpoints differing in just one coordinate. The paper's coloring forbids even one such batch.

This is a statement about running the displayed procedure. The *existence theorem* for the coloring records only properness and efficient lookup. It does not force every witness to use first-fit. No computation on a trillion vertices is needed for the proof.

## What the two procedures do

* [The grid parameters][parameters] are $q=256$, $\kappa=1/4$. The paper [pads to a power of $q$][pad]. Lean [uses the integer logarithm plus one, colors the grid, then restricts][restrict]. At this size both use five coordinates and the restriction omits exactly one point.
* The paper ensures distinct same-color points differ in at least $\kappa m=5/4$ coordinates, hence at least two. It uses this to deduce equation (3.2), a squared distance of at least $5/4$.
* The Lean graph directly forbids distinct points with squared distance below $5/4$. Its only neighbors are unit steps. The [loop][loop] scans colors from zero and picks the first absent from all neighbors' current entries, including zeros at unvisited vertices. The [loop implementation][while] iterates these updates. The [listed-set wrapper][listed] just renumbers vertices. At a point of degree at most six, at most six values can be excluded. Its final color is in $0,\ldots,6$, even though 8,192 colors are available.

## Counting forced collisions

Fix the last four coordinates at any corner $c\in\{0,255\}^4$. Consider the 234 anchors $(t,c)$ for $0\le t\le233$. Each has at most two neighbors in the first direction and one in each other direction. With at most seven colors, the fewest unordered same-color pairs occurs with color class sizes differing by at most one. Moving a point from a larger class to one at least two smaller decreases the number of pairs. Thus an intact line contributes at least

$$
3\binom{34}{2}+4\binom{33}{2}=3,795
$$

pairs. A line missing an anchor still contributes at least $2\binom{34}{2}+5\binom{33}{2}=3,762$. The 16 lines are disjoint.

Take such a pair $(a,c),(b,c)$ with $a<b$. The gap $d=b-a$ is between 2 and 233 by properness. Choose a four-tuple $w$ with digits from 0 to 233 and

$$
\sum_i w_i^2=54,612-d^2.
$$

[The finite check][check] supplies two distinct choices for every gap by matching two sums of two squares. Reflect from the corner, setting $z_i=|c_i-w_i|$. Use the two ordered pairs

$$
((a,c),(b,z)),\qquad ((b,c),(a,z)).
$$

The two choices of $w$ give disjoint sets of partner points, so one choice survives the single omission. The pairs have equal vector sum, squared distance and first color. Both squared distances are 54,612, strictly inside the dropped window of half-width $5/8$ about $54,612.5$. They therefore have the same [batch label][near] and both belong to that batch. Both cross distances are $54,612-d^2$ in squared units. They lie outside the window, as required by [the induced matching lemma][matching].

**Why the count is of distinct batches.** From a sum label, the last four entries identify the corner. They are at most 233 for a zero coordinate and at least 277 for a 255 coordinate. Subtracting $2c$ from those entries and taking absolute values recovers $w$, so its norm determines $d$. The first entry gives $a+b$. Together they determine $a,b$ uniquely. Thus different anchor pairs give different labels, regardless of which available option is chosen. The count is at least $15\cdot3,795+3,762=60,687$.

**Consequence.** A proof step deleting one coordinate and claiming the remaining coordinates determine the first endpoint within a batch works for the paper's coloring at this size. It fails for the displayed Lean procedure. Neither main theorem needs that step. Both need the cross pairs to be kept, which follows from the common squared-distance condition. The [separate cost analysis](README.md) consequently uses the coordinate argument only for the paper's construction. This is distinct from the kept fraction and limiting exponent questions in [#87](../../resource-counts/Grid.md) and [#88](../../resource-counts/Uniform.md).

Run `python3 -B greedy.py` with Python 3.10 or newer. [Recorded results](greedy.log) cover the 232 gap values, both choices for all 16 corners and the uniqueness of first-coordinate keys. The first-fit and pigeonhole arguments are written proofs. We did not run the full grid, extract a program or recompile Note 183.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/batches.tex#L5-L29
[school]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Schoolbook.lean#L15-L23
[algorithm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Algorithm.lean#L14-L33
[parameters]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L21-L42
[near]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L109-L124
[pad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/algorithm.tex#L12-L15
[restrict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Computing.lean#L59-L94
[loop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Background/Loops.lean#L39-L82
[while]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/WordRAM/Fast/Loops.lean#L14-L36
[listed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Background/Listed.lean#L148-L168
[matching]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L138-L152
[check]: greedy.py
