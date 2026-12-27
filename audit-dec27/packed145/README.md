# Note 145 · How wide must the numbers be?

**The wire lower bound still holds if all numbers must be distinct and their width is only slightly above the minimum.** For some fixed $0<\beta<1$ and $c>0$, take $N=2^\ell$ numbers of $q=\ell+\lceil\ell^\beta\rceil$ bits, with total input length $m=Nq$. For infinitely many $\ell$, any circuit sorting just the distinct inputs uses at least $m(\log_2 m)^c$ wires. At $q=\ell$ every distinct input has the very same sorted output, so constant outputs suffice.

The [paper][paper] and [formal statements][formal] agree. Theorem 1.1 covers all large lengths of a map with extra control bits. Corollary 1.2 concerns ordinary number sorting at infinitely many lengths, with width $C\ell$ for some fixed integer $C\ge1$. The [proof in the paper][proof] and [Lean reduction][numbers] use one sorter per block. The stronger conclusion above follows by putting many blocks through **one** sorter. It is a consequence of the intermediate theorems. This check adds no defect to findings 77 and 78.

## One sorter for all blocks

Use [the correlation bound behind both results][main]. Its [choice of level][choice] fixes $L\ge2$ and a natural $C_0$ independently of the integer $A$. At budget $A^9$ it gives $j\ge1$ with

$$
b=L^{15+j}\le(A^9+2)^{C_0}\le A^D,\qquad D=10\max(C_0,1),\quad A\ge2.
$$

For all sufficiently large $A$, [the wire lemma][hard] rules out $6A$ wires per payload bit for **every** positive block count $T$ at this level. The [task][block] sorts $T$ independent blocks, each with $W=2^{b+1}$ records carrying a $3b$-bit key and a $w=128Lb$-bit payload. The output consists of just the payloads in stable key order. The selected $b$ tend to infinity. Otherwise along a subsequence the same single-block task would need unboundedly many wires, contradicting the [finite upper bound][projection].

Put $\delta=1/(4D)$ and $\beta=(1+\delta/2)/(1+\delta)$. For **each integer** $\ell$ in $[b^{1+\delta}, b^{1+2\delta}]$, take $T=2^{\ell-b-1}$ so $TW=N$. Encode each record by concatenating these fields from high bits to low bits.

| Field | Width |
| --- | ---: |
| Zero padding | $q-\ell-3b-w$ |
| Block number | $\ell-b-1$ |
| Key | $3b$ |
| Index within the block | $b+1$ |
| Payload | $w$ |

This fits for large $b$ since $\ell^\beta\ge b^{1+\delta/2}\ge(3+128L)b$. The block number and index distinguish every pair of slots, even if all keys and payloads coincide. Numerical order sorts first by block, then by key, then by original position. Reading the low $w$ bits therefore returns exactly the required block outputs.

Both transformations just select bits or constants. More precisely, take the total function computed by the candidate circuit on all inputs, including arbitrary answers on inputs with duplicate numbers. Apply [the projection lemma][projection] with one copy to that function. Every encoded input satisfies the promise, so the composition computes the total block task in the [original wire model][wires]. Thus its wire count $s$ satisfies

$$
s>6ANw,\qquad
\frac{s}{m}>\frac{6Aw}{q}\ge384L\,b^{1/D-2\delta}=384L\,b^{1/(2D)}.
$$

Here $q\le2\ell$ and $\log_2 m\le2\ell\le2b^{1+2\delta}$ for large $b$. Any $0<c<1/(2D(1+2\delta))$ now works eventually on these intervals. This argument gives no control over possible gaps between intervals.

## Is the index wasting bits?

**The width $\ell+3b+w$ before padding is optimal for this kind of encoding.** Assume each slot independently sends one code depending only on its slot, key and payload. The codes must all be distinct on every assignment. A decoder must recover the stable payload output with no separate access to the input. Allow even a decoder that sees the codes in their original order and does the sorting itself.

Codes from different slots have disjoint ranges, because the two entries can be chosen independently. At a fixed slot, a collision between two entries would force identical payloads. To see this, set the background at every other slot to the second entry. One test gives a constant output, so the exceptional payload must agree.

Now suppose the two keys differ, say $k<k'$. Use a background with a different payload. The exceptional payload is visible exactly at its rank, so that rank must agree for the two keys. Against background key $k$ the zero-based ranks are $i$ and $W-1$, where $i$ is the slot’s index in its block. Against $k'$ they are $0$ and $i$. This requires both $i=W-1$ and $i=0$, impossible for $W\ge2$. There are consequently at least $N2^{3b+w}$ different codes.

**Allowing a joint encoder changes the answer.** If only a sorted list of distinct values reaches the decoder, a counting bound still applies. Fix equal keys in each block so that every payload array occurs as an output. Using $N!\ge(N/e)^N$ gives

$$
2^{Nw}\le {2^q\choose N}\le(e\,2^{q-\ell})^N<2^{N(q-\ell+2)}.
$$

Thus $q\ge\ell+w-1$. This last limit is attainable with unrestricted computation when $N\ge16$ is a power of two and $w\ge3$. At equality divide the value space into $N/16$ groups, each with 64 labels and $2^{w-3}$ suffixes per label. In each group select 16 different labels and one suffix per chosen label. That gives more than $2^{16w}$ choices since $\binom{64}{16}=488526937079580>2^{48}$. Fix an injection for each chunk of 16 output payloads. Sorting preserves all choices. Such an encoder can already compute the answer, so this demonstrates information capacity only. No low-cost circuit follows.

## Replay and scope

Run `sh replay.sh` in this directory with Lean 4.34.1. [Packing.lean](Packing.lean) checks the order, distinctness, low digits, range, powers of two and finite counting factor. [Width.lean](Width.lean) checks injectivity and the exact lower bound from distinctness and the single-exception tests. The [runner](replay.sh) compares [13 axiom reports](expected.log). Both files use Std and independently defined finite models. The link to the upstream stable sorter, circuit composition, asymptotics and joint coding argument are written proofs. This replay does not rebuild the upstream theorems.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/intro.tex#L13-L22
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/bounds.tex#L34-L37
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Statements.lean#L31-L38
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Main.lean#L20-L27
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets/Unpredictable.lean#L15-L25
[hard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets/HardLevel.lean#L21-L36
[block]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Definitions.lean#L55-L87
[numbers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets/Numbers.lean#L14-L47
[projection]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets/Restriction.lean#L47-L78
[wires]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Definitions.lean#L24-L31
