# Note 168 · One classical conversion costs exactly two quantum queries

**Finding 97 has a consequence in the reverse direction too.** Given the [oracle for Lean's objective][xor], one classical query suffices to answer a paper query. **Exactly two** Lean queries are necessary and sufficient to implement the [paper XOR oracle][model] exactly on arbitrary quantum states. This holds on the full support of the [random construction][instances] for every $P\ge2$, $h,L\ge1$, $n\ge4Ph16^L$, including both [published schedules][params] for large $n$. The lower bound allows arbitrary workspace, superpositions over different addresses and an auxiliary state depending on the instance.

**Theorem 1.3 survives.** The [paper][main] and [formal Theorem 1.3][thm] ask for [hard distributions][formal]. The [Lean proof][proof] establishes resistance directly for [any fixed function of the address, history and outmap][resists]. Both answers have this property. The separation below concerns exact implementation. It gives no average-case separation for finding the sink.

## Why two calls suffice

Fix the same underlying instance in both formats, using the [joint construction][joint]. The [Lean number][position] determines a list with one bit for each completed write, 1 for heavy. The list is shorter than $n$ by the [script depth bound][depth], so its rank is injective. Reading the bits in a different fixed order is a permutation of the answer coordinates. Replay the public control flow using the bits and sizes. In the [paper history][run] each completed ordinary write contributes 0 and the complemented test bit. A completed terminal write contributes only 0. If the list runs out at a pending write, emit 1 for refusal. Lean's [earlier insertion of heavy witnesses][early] does not constrain disjoint writes. In a passed phase those blocks are never touched again, and on descent both versions keep them. This recovers the [paper value][print] and outmap. Obtain the Lean answer into a blank register, XOR the decoded answer into the requested register, and call the Lean oracle again to clear the temporary answer.

## What one call would imply

Write $A_I(w)$ for a Lean answer and $B_I(w)$ for a paper answer, each including the outmap. A circuit with one call applies an instance-independent isometry, a Lean XOR query, then another instance-independent isometry. Purification permits retained work registers. In the Fourier basis of the answer register the query is diagonal, with signs

$$
c_I(i)=(-1)^{a\cdot A_I(w)},\qquad i=(w,a,\text{work index}).
$$

For exact simulation the final joint state must be the requested pure output times an auxiliary vector $g_I$ independent of the query input. Indeed a pure marginal forces a product, and applying the circuit to superpositions of basis inputs forces the same auxiliary vector throughout. This permits an arbitrary instance-dependent global phase.

Use two query inputs. The first is $|u,0\rangle$. The second uses address $v$ and the Fourier character of one chosen paper answer bit $F(I)$, so its requested action is multiplication by $(-1)^{F(I)}$. Let $p_i,q_i$ be the respective squared amplitudes just before the Lean query. Both distributions are fixed independently of $I$.

* Suppose $N$ instances give distinct paper replies at $u$ and identical Lean replies throughout a set of addresses $R$. The $N$ post-query states for the first input are orthonormal. Their sum has squared norm $N$. Projected onto modes with address in $R$, its squared norm is $N^2p(R)$. Hence $p(R)\le1/N$.
* Consider any pair $I,J$ differing in Lean replies only on $R$ and with the same paper reply at $u$. The first input gives $\langle g_I,g_J\rangle=\sum_i p_i c_I(i)c_J(i)$. The second gives the same inner product as $\sum_i q_i c_I(i)c_J(i)(-1)^{F(I)+F(J)}$. Subtracting each sum from 1 and dividing by 2 shows

$$
q\{i:c_I(i)c_J(i)\ne(-1)^{F(I)+F(J)}\}
=p\{i:c_I(i)\ne c_J(i)\}\le1/N.
$$

It suffices to cover all modes by fewer than $N$ such mismatch events.

## Legal instances giving the cover

Use the [top level][script] with $4P$ blocks of size $b=16^Lh$ on the active coordinates. Ignore padding and set $t=2P$. In all instances the first phase writes zeros with a fixed partition. Call its first block $H$ and the remaining blocks $G_1,\ldots,G_{4P-1}$. Let $R$ consist of addresses with fewer than $h$ ones in $H$. Exactly those addresses pass the first phase at block 1. Let $u$ have exactly $h$ ones in $H$ and zeros elsewhere. It passes at block 2. The two branches have disjoint [phase names][names], since the sequence of successively smaller remainders permanently records the first one. A descent cannot return. All unspecified data are held fixed outside the branch being varied.

**Reference family.** Vary only the phase after block 2. At $u$, make the next $t-3$ blocks heavy by putting $h$ fixed ones in each, leaving their other bits arbitrary. Make the next block all zero, hence light. The [half-size rule][run] now finishes with zeros. Distinct choices give distinct outmaps at $u$. No address in $R$ reaches the varied phase. Take $N=12P+1$ choices, possible since $2^{(t-3)(b-h)}\ge2^{15(2P-3)}\ge12P+1$.

**Test address.** Let $v$ have ones precisely on an $h$-set $X$ outside $H$. Use the bit in the complemented paper history at position $2(t+3)-1$, numbering from one. On our runs at $v$ it is 1 exactly if write $t+3$ occurs, since all writes complete and the final write has no paper test. All remaining comparisons vary only the branch after block 1, so have identical replies at $u$.

**Removing other addresses.** For each $G_j$ choose three pairwise disjoint subsets of size $h-1$. For each such subset $D$, let the next phase begin with $G_j$ and write $v$ with the bits in $D$ flipped. At $v$ this passes immediately. Compare two choices of the following phase. Make every block heavy until a first light at cumulative block count $t$ or $t+2$ respectively, by disagreeing with $v$ on exactly $h$ positions in each heavy block and matching on the light one. Both runs finish with one terminal write. The selected paper bit differs.

At any address outside $R$ the two Lean replies coincide. Inside $R$, if $w$ differs from $v$ on a nonempty set $E$ in $G_j$, one of the three subsets satisfies $2|E\cap D|<|E|$. Then $|E\triangle D|\ge h$, so this address misses the varied phase as well. Equal Lean answers and opposite requested signs cover every mode at that address. This uses $3(4P-1)$ pairs.

**The remaining addresses.** Such $w$ are in $R$ and agree with $v$ on every active coordinate outside $H$. Their disagreements in $H$ and all padding bits are fixed across the next four instances. Take three disjoint $h$-sets outside $H\cup X$, with union $Y$. After $t-1$ successive first-block passes, write the following ordinary blocks in a single phase until its first light, then finish with zeros. All preceding passes match $v$ and avoid $X\cup Y$.

| Instance | Lean test suffix including terminal | Outmap at $v$ | $F$ |
| --- | --- | --- | --- |
| A | 01 | $X$ | 0 |
| B | 101 | $X\cup Y$ | 0 |
| C | 00 | empty | 0 |
| D | 11100 | $Y$ | 1 |

In A and B leave $X$ for the terminal write. In C and D match it in the last ordinary light block. B uses one heavy block disagreeing on $Y$. D uses three, each disagreeing on one of its constituent sets. Complete the blocks arbitrarily with matching coordinates. There is room since $b\ge16h$ and $t+3\le4P$. These are top-level runs with no descent or refusal.

The four outmaps XOR to zero at each remaining address. So do the four [Lean ranks][position]. Each rank is the history padded on the right to $n$ bits, plus its count of zeros. The displayed suffixes XOR to zero after padding. The zero counts including the common prefix are $t,t,t+1,t+1$, and fit in the unused low bits since $n\ge64P$. Thus no carries reach the high bits. Both copies of the outmap, in the value and in the reply, cancel too.

Every Lean character therefore has sign product $+1$ on the quartet. The requested signs have product $-1$. At least one comparison of A with B, C or D is a mismatch. These last three pairs give $12P$ events altogether. Their total mass is at most $12P/(12P+1)<1$, contradicting coverage.

## Verification and limits

[Coherent.lean](Coherent.lean) checks the weighted orthogonality bound, mismatch identity, transfer, cover contradiction, three-set test, parity argument and concrete 128-bit rank cancellation ([seven axiom reports](Coherent.log)). [oracles.py](oracles.py) verifies the pinned [paper evaluator][code] by digest and the copied position definition by source comparison. It exercises all displayed runs, sample bypasses and the $12P+1$ reference replies at four parameter pairs ([output](oracles.log)). The quantum reduction, realization for arbitrary parameters and universal address argument are written proofs. The finite check does not enumerate the cube or build the upstream project.

With the pinned Mathlib dependencies on LEAN_PATH, Lean 4.34.1 and SOURCE set to the pinned checkout, run from this directory.

~~~sh
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Coherent.lean
python3 -I -B oracles.py "$SOURCE"
~~~

[joint]: ../../audit-dec27/joint168/README.md
[instances]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/construction.tex#L9-L25
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L9-L16
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L50-L61
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/intro.tex#L15-L39
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Statements.lean#L24-L36
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Main.lean#L45-L57
[resists]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds.lean#L44-L67
[position]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/UniqueSinks.lean#L167-L225
[run]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/construction.tex#L31-L57
[early]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Construction/Runs.lean#L172-L193
[print]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L62-L71
[script]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Construction.lean#L138-L161
[names]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Construction.lean#L78-L96
[code]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/code/cube.py#L47-L102
[xor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Definitions.lean#L65-L87
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds.lean#L20-L42
[thm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Statements.lean#L79-L80
