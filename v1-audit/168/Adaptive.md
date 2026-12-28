# Note 168 · The extra test can reveal a linear number of bits

**Finding 97 persists on the actual random cubes.** On the paper's [query parameters][choice], a deterministic strategy asks at most $m+2\le n+2$ questions. Give an observer the addresses and **every** printed objective value and outmap, even the true sink. The probability that the observer can reconstruct all the Lean answers at those same addresses is at most

$$
2^{-m/16}+\varepsilon,\qquad
\varepsilon=3k e^{-h}+(m+2)\left(k e^{-49h/8}+(L-1)m e^{-h/4}\right),
\quad k=m/(16h).
$$

Here $m=4Ph16^L$ is the active dimension. The estimate holds for $L\ge1$, $h\ge2$ and $P\ge1$. On the stated query parameters $m>n/256$ and $h=\Theta(\log^2 n)$, so the error is smaller than every inverse polynomial eventually. This is a same-address comparison under the [joint construction][joint]. The observer can use arbitrary computation and independent coins. **Additional oracle calls are a different question.**

This tests a possible gap in [Theorem 1.3][main]. An [earlier calculation][joint] shows that on any polynomial number of addresses chosen **before seeing answers**, filling in heavy at every completed final write recovers the extra tests with probability tending to one. The opposite result below rules out extending that reasoning to adaptive queries. The actual proof covers the extra information directly. [Four rounds suffice](Batches.md) with a larger batch of questions, including on the parameters of the round theorem.

## The strategy

Use the [paper's random tree][tree]. At each level follow the decoy of the first phase, with no blocks removed. At level one call its string $Y$ and its level-zero decoy string $B$. There are $k$ ordered blocks of size $16h$, with $4\mid k$. Regard a string as the set of its ones. Use zero padding beyond the active coordinates throughout.

First analyze the level-one run alone. Every query reveals the target by adding the address to the outmap modulo two. The [printed value][valueP] gives the history. The public rules determine which bits to read, including the index of the first light block. [Lean tests even the terminal write][finish] and [encodes the result][valueL]. The strategy uses only the paper answers. Abort on an inconsistent response or on exceeding the stated budget.

Assume each block contains at least $h$ positions in $Y\cap B$, at least $h$ in $E=Y\setminus B$, and at least $4h$ zeros of $Y$. Call this the count event.

1. **Read the two strings.** Query zero. All blocks are heavy and the base write completes because $Y\cap B$ retains $h$ disagreements per block. This gives $B$. Query $B$. All blocks are heavy because of $E$. Writing the base would remove every disagreement, so [the write is refused][run] and the target gives $Y$.
2. **Find the blocks of some ones.** Start with $D=E$. For each $x\in E$ in coordinate order query $Y\mathbin{\triangle}(D\setminus\{x\})$. If all blocks are heavy, delete $x$. Otherwise retain it and record the first light index. Only its block could have become light. The block then has exactly $h$ members of $D$ and can never lose another. Thus the final $D$ has exactly $h$ marked positions per block, all with known indices. Every all-heavy trial refuses the base write because all disagreements lie in $E$.
3. **Read a prefix.** Put $j=3k/4$. A retained trial at index $j$ already gave the set $S$ of all ones of $Y$ in blocks 1 through $j$. In fact the first light at $j$ triggers the [half-size cutoff][run], which writes zeros on the rest. The target is precisely $S$.
4. **Ask about each zero.** Take $S$, remove the marked positions with index strictly below $j$, and add any fixed $h-1$ ones of $Y$ outside $S$. For each $x$ with $Y_x=0$, query this same set with $x$ added. Earlier blocks remain heavy. Block $j$ has at most one mismatch and is light since $h\ge2$. The paper history is the same for all these queries and the target is always $S$. The zero write on the tail sees exactly $h-1+\mathbf 1_{\{x\text{ in tail}\}}$ ones. **The extra Lean bit tells whether $x$ lies in the last quarter of blocks.**

The trial loop and final probes together cost $|E|+m-|Y|\le m$ calls. If a trial passes early, use only the first light index for subsequent choices. This restriction on the strategy matters for the proof.

## Why the entire printed transcript can miss the answers

Realize the uniform partition by a random permutation into ordered slots. Pair the third quarter of blocks with the fourth quarter in order. In each matched pair, pair the first $4h$ zero slots of $Y$ on each side in order. There are $kh=m/16$ pairs of positions. Reveal the assignment of coordinates to slots except for which of the two coordinates occupies which slot in each pair. Even with $B,Y$ and all other independent components revealed, conditional on the count event these choices are independent fair bits. Swapping a pair preserves the zero slots, the selection rule and the count event.

No such swap changes a printed response in the level-one experiment.

* The two initial answers and all first-light indices are fixed. Every trial disagreement is in $E$.
* If a trial passes before block $k/2$, all swapped coordinates stay in the remainder. The remaining set, its increasing order and the next phase name are identical. Thus even the unused portion of this answer agrees.
* From block $k/2$ onward a pass triggers the zero write. Only zeros move, so the target agrees. The same holds on all final probes, even when the added position moves across the cutoff.

The sink is unchanged as well. It follows first-block passes at the root and never needs a decoy. When $L=1$ the first block is itself unchanged. In contrast, the extra bits on the final probes determine which coordinate of each pair lies in the last quarter. Therefore any guess based on the whole printed transcript succeeds on at most one of $2^{m/16}$ assignments, even given all the other information just described.

These bits also describe genuine differences in outmaps elsewhere. For a third-quarter block $a$, remove one of its marks from the final $D$, insert a zero position $x$ from a pair involving that block, and query $Y$ with these disagreements. If $x$ belongs to $a$, all blocks are heavy and the base write is refused because every other block would lose all disagreements. The target is $Y$. Otherwise block $a$ is light and the target omits the ones beyond it. This is an extra query in the level-one experiment. The interchangeability claim here concerns only the original list of questions.

## Lifting the comparison to the actual distribution

The two counts involving $B$ each have mean $4h$ in a block. The probability of falling below $h$ is at most $e^{-9h/8}$ each by the binomial lower tail. The zero count has mean $8h$ and falls below $4h$ with probability at most $e^{-h}$. This costs at most $3ke^{-h}$ overall.

In the ideal experiment the strategy's addresses depend only on $B,Y$ and the initial level-one partition. For a trial which starts a second phase there, the next string is fresh. A block of size $16h$ is light with probability at most $e^{-49h/8}$ by Hoeffding. Union bound over at most $k$ blocks per trial, even if a phase is visited repeatedly. Except for this loss every ideal query has at least $kh/4$ [persistent positions][persist]. Indeed an all-heavy phase leaves at least $h$ per block, a cutoff has at least $k/2-1\ge k/4$ preceding heavy blocks, and an early pass followed by an all-heavy phase leaves more than $k/2$ such blocks. The block sets are disjoint within a phase and the retained witnesses have never been overwritten with a matching bit.

Now prepend the public history of complete all-heavy phases on the path down from the root, always on all $m$ coordinates. This defines the predicted full transcript. Work upward from level one, fixing the deeper data first. At each step the number of parent blocks is one sixteenth of the child count. The child supplies at least $4h$ persistent coordinates per parent block **in total on average**, which is the hypothesis of the [spread lemma][spread]. The secret of the parent phase is fresh. Except with probability at most $m e^{-h/4}$ per step per query, every block keeps $h$ witnesses. Then the [copy lemma][copy] preserves the target and history after the prefix, including completion of the terminal write and its test, and gives at least $h$ persistent positions per parent block. This supports the next step. Early addition of witnesses in [Lean][leanrun] has the same behavior by the [joint construction][joint].

On this simultaneous event the actual adaptive addresses coincide with the ideal ones by induction. The resulting union bound is precisely $\varepsilon$ above. We apply the fair-bit count **before** subtracting the coupling failures. Conditioning on successful copying could bias the swaps.

## Where the challenge stops

The [formal lower bound][resist] handles answers computed from the entire Lean history and outmap. The [simulation argument][hybrid] uses a round-dependent predictor with access to released random components. It does not ask the printed answers alone to predict the additional tests. For $L\ge2$ the bits isolated here concern a decoy never entered by the sink. This proves a substantial information difference in the actual distribution. It gives no faster algorithm for finding the sink and no counterexample to the lower bound.

## Checks

[Python](adaptive.py) runs the pinned [paper code][code] with instrumentation recording the final comparison. On 256 coordinates, all 64 choices of six swaps yield one printed transcript and 64 different lists of terminal bits. On 2,048 coordinates it also checks two opposite choices of 128 swaps with a full ancestor phase. These are legal instance dimensions, with smaller thresholds than in the asymptotic choice. The script checks the error arithmetic at four larger lengths. [Lean](Slots.lean) checks the deletion test, the final comparison and uniqueness of a successful guess given an invariant transcript. The distribution, coupling and probability statements are written deductions. We did not rebuild the upstream project. Compare with the [experiment log](adaptive.log) and [axiom log](Slots.log).

~~~sh
set -eo pipefail
python3 -B adaptive.py /path/to/crypto-notes | diff -u adaptive.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Slots.lean | diff -u Slots.log -
~~~

[joint]: ../../audit-dec27/joint168/README.md
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/intro.tex#L15-L40
[tree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/construction.tex#L5-L25
[run]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/construction.tex#L30-L61
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L49-L61
[valueP]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L63-L72
[valueL]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/UniqueSinks.lean#L165-L225
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Construction.lean#L78-L96
[leanrun]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Construction/Runs.lean#L170-L193
[persist]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/prediction.tex#L7-L35
[spread]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/prediction.tex#L57-L69
[copy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/prediction.tex#L39-L55
[resist]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds.lean#L43-L67
[hybrid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L15-L40
[code]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/code/cube.py#L47-L102
