# Finding 64 · Two walks with identical shuffle counts and opposite mixing behavior

**The difference reaches the numerical range of the doubling theorem.** Two walks can use the same moves and give exactly the same expected count for every possible shuffle of every tuple length. One is almost uniform. The other is almost as far from uniform as possible and still fails the mixing test after doubling. The theorem requires each input law to mix t points. Its proof forms a comparison law using two independent draws. The raw shuffle counts alone cannot establish the mixing premise.

The [overview](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/README.md#L19-L33) describes a sum of squared eigenvalues bounded by a mean square of shuffle counts. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/idea.tex#L3-L15) switches to the walk that applies one move and undoes an independent one. We test what happens if the original walk is used directly.

## Parameters inside Theorem 1.3

Use n = 2²⁸ labels and t = 2²⁶ points. Then 3t ≤ n and 10⁶(ln n)² ≤ t ln t, since ln 2 < 1 and 10⁶·28² < 26t. These meet the [exact threshold](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Definitions.lean#L48-L64). Use the [intermediate length chosen in Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L87-L109).

| Quantity | Value |
|---|---:|
| Starting length t | 67,108,864 |
| Added entries j = ⌊t ln t / (16 ln n)⌋ | 3,894,710 |
| Long tuple length ℓ = t+j | 71,003,574 |
| [Positions shuffled](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/AddingEntries.lean#L30-L47) h = ⌊ℓ/2⌋ | 35,501,787 |
| Target length t′ = ⌊t + t ln t / (40 ln n)⌋ | 68,666,748 |

Write aₖ for the sum over starting k-tuples and destinations of the squared transition probabilities. Mixing means aₖ ≤ 2. The [doubling theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Statements.lean#L68-L77) requires each input to mix t points. Its output bound at t′ is 1+3/t.

## Walk A passes the actual mixing test but fails the direct shuffle inequality

Let s = t/2. Choose uniformly from the set S consisting of the identity and all permutations fixing fewer than s labels. Write M = |S|. A uniform random permutation fixes a specified set of s labels with probability (n−s)!/n!. Summing over the choices of the set bounds the excluded fraction by 1/s!, strictly since the identity is retained.

Thus M > n!/2. The set contains the identity and is closed under inverses. It generates the full symmetric group, since S and any translate of S intersect and consequently every permutation is a product of two moves.

For any ordered k-tuple and destination at most (n−k)! permutations carry one to the other. Each transition probability is at most (n−k)!/M. The same upper bound holds after two moves by averaging over the first. Each row sums to one and there are (n)ₖ = n!/(n−k)! rows, so for **both** one and two steps

> aₖ ≤ n!/M < 1 + 1/(s!−1) ≤ 1 + 1/n.

Here s(s−1) > n. This proves the required conclusion for A independently, with room to spare.

Now shuffle the first h coordinates of an ℓ-tuple. The remaining ℓ−h ≥ s entries have to stay fixed. The only possible move in S is the identity, and that move realizes only the identity shuffle. Thus the mean squared [twisted trace](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/TwistedTraces.lean#L20-L26) is

> ((n)ℓ/M)² / h! < 1,

since (n)ℓ/M < 2/(n−ℓ)! ≤ 1. The original transition matrix is symmetric. Its sum of squared eigenvalues equals aℓ ≥ 1 by the row sums and Cauchy–Schwarz. **The direct inequality therefore fails even for a law satisfying all the input conditions of Theorem 1.3.** The [separate positivity condition of Corollary 5.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/TwistedTraces.lean#L71-L76) cannot be dropped.

## Walk B has the same raw observations

Group the moves in S by their exact set of fixed labels and by their cycle lengths. Within each group choose one representative as follows. List the moving labels in order. For each cycle of length r ≥ 2, place ⌊r/2⌋ successive disjoint pairs from the list into consecutive slots of the cycle. Reserve the remaining labels to fill the last slots of the odd cycles. A cycle of length r accommodates at least r/3 pairs.

Sample a move as in A. With probability 1/n keep it. Otherwise replace it by the representative of its group or the inverse of that representative, with equal probability. Call the resulting law B.

- B has exactly the same support and inverse symmetry as A. Every sampled move preserves its entire fixed set, so each particular tuple has the same return probability under A and B.
- The cycle lengths are unchanged. For any shuffle, relabeling all the entries gives a bijection between the tuples counted for a permutation and its conjugate. Therefore **every expected twisted trace agrees**, even for shuffles of all coordinates.
- The total variation distance of A from uniform is the excluded fraction, less than 1/s!. In contrast, at most 4ⁿ representatives and inverses account for at least 1−1/n of B. There are at most 2ⁿ fixed sets, at most 2^(n−1) cycle types by counting ordered compositions of n, and two orientations. Under uniform sampling their mass is at most 4ⁿ/n! ≤ 2⁻ⁿ < 1/n, since n! ≥ (n/2)^(n/2) ≥ 8ⁿ here. Thus B's distance from uniform is **at least 1−2/n**.

At least n!/3 permutations have no fixed points, by inclusion–exclusion through the term −1/3!. All lie in S, so A assigns them mass at least 1/3. Every such representative maps each even label 2i to 2i+1 for 0 ≤ i < ⌊n/3⌋, using labels numbered from zero. The event of choosing the forward representative of a move with no fixed points has probability at least (1−1/n)/6 ≥ 1/12. The inverse orientation has the same bound. A forward step followed by an inverse step returns all these even labels simultaneously, even when their cycle types differ.

The one-point collision score is therefore at least ⌊n/3⌋/12² for B and at least ⌊n/3⌋/12⁴ for B². The scores [increase with tuple length](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L55-L62). To see this directly, each starting label has the same number L of extensions to a longer tuple. For each extension, splitting a destination probability among L possible extensions reduces its sum of squares by at most a factor L. Adding over the L starting extensions cancels that factor.

| Walk | Input at t | After two steps at t′ |
|---|---:|---:|
| A | ≤ 1+1/n | ≤ 1+1/n |
| B | ≥ 89,478,485/144 | ≥ 89,478,485/20,736 > 4,300 |

The raw observations cannot even tell whether the mixing premise holds. B fails that premise. Neither row contradicts the theorem.

## An exponential separation after two moves

The table uses just one-point behavior. Counting the destinations of entire tuples gives a much stronger bound.

Let C be the representatives and their inverses used above. With probability p = (1−1/n)² both independent moves use this part of B. Their product then lies in C·C, a set of at most 16ⁿ permutations. For **each** starting t′-tuple these products give at most 16ⁿ possible destinations carrying total probability at least p. By Cauchy–Schwarz, the sum of squared probabilities in that row is at least p²/16ⁿ. Adding over all rows gives

> a_{t′}(B²) ≥ (n)_{t′}(1−1/n)⁴ / 16ⁿ.

Each of the t′ factors of (n)_{t′} is at least n/2 = 2²⁷. The fourth power exceeds 1/2. The resulting score is **greater than 2^780,260,371**, since 27t′−4n−1 = 780,260,371. Even using only t′ ≥ n/4 and a fourth power above 1/16 gives the simpler lower bound 2^(11n/4−4) = 2^738,197,500. A's corresponding score is at most 1+1/n.

The same set C·C witnesses a total variation distance from uniform **greater than 1−2/n** for B². Indeed, n! ≥ (n/2)^(n/2) implies that its uniform mass is at most 16ⁿ/n! ≤ 2^(−19n/2) < 1/n². Its mass under B² is at least (1−1/n)². Subtracting gives the stated distance. A² stays within 1/s! of uniform because multiplying by a second independent move averages translates of A, each at the same distance from uniform.

## What the diameter proof uses

Lean [forms the comparison law](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Fourier.lean#L20-L24) from independent draws. Its matrix is [the original matrix's adjoint times itself](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Fourier.lean#L54-L60), which [ensures positivity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Fourier.lean#L83-L91). Its fixed-point trace [equals the collision score](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L33-L36). For differing input laws, [one of the two comparisons provides an upper bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L69-L73). [Theorem 1.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L113-L118) applies the inequality there. The comparison law can differ between A and B because combining two draws depends on how the cycles align across their labels.

The diameter proof [first chooses a small subset of generators](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/FewPoints.lean#L139-L153). Our dense examples test Theorem 1.3 directly. We make no claim that this preliminary selection produces either example. Its initial mixing estimate [allows directed moves](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/FewPoints.lean#L128-L135). The [word-length argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L50-L74) uses powers of the original law supported on generators and the identity. Taking two draws for analysis inserts no inverse-generator steps into that word. There is no extra cost in the diameter bound.

## Reproduction

Run `python3 -B same_traces.py` and `lean +leanprover/lean4:v4.34.1 -DautoImplicit=false -j1 TraceGap.lean`. The [Python check](same_traces.py) enumerates the supports on four through eight labels. With six labels, s = 2 and four-entry tuples it computes both walks and both comparison walks exactly. The two raw shuffle means are both 648/2809. After doubling, A's collision score is 197631972/197262025 and B's is 28988105123/10652149350 > 2. See the [exact output](same_traces.log).

Run `python3 -B concentration.py` for the [exact two-step calculation](concentration.py). It compares integer exponents and rational probabilities without constructing the permutations. See the [arithmetic log](concentration.log).

The [Lean file](TraceGap.lean) checks the pair count, the density and variation arithmetic, the threshold parameters after bounding ln 2, and the small-example inequalities. See the [axiom report](TraceGap.log). The large construction and the probability arguments are written proofs. The large symmetric group was never enumerated.
