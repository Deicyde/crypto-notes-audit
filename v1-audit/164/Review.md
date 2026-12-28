# Note 164 · Does counting reads cost extra width?

**No extra bits for the instruction clock or output are needed in the deterministic RAM remark.** Even if the answer is printed long before the machine halts, a branching program can stop at the first print. On any run that eventually halts with exactly one correct bit, that bit must already be the answer. This checks the exact space budget in [the paragraph after Definition 1.1][paper]. It also explains why replacing steps by reads in [the random-stream corollary][ram] needs a separate qualification.

## What needs to be remembered

Fix the machine, input length, layout, word size and a single input-independent stream. Designate any collection of successful runs with at most $R$ input instructions. Allow different halting times and any amount of internal computation. Call the state just before an input instruction or the first print a boundary, ignoring the rest of the run after that print.

Let $W\ge1$ bound the number of **distinct configurations at these boundaries** over the designated runs. One branching program of width $W$ and $R$ layers agrees with every designated answer.

1. Give the boundary configurations distinct names. Starting from the initial state, follow internal instructions to the first boundary. This choice is independent of input values because length is fixed. Only the [input instruction][exec] can inspect an input word.
2. At an input, query the prescribed bit and follow internal instructions from the resulting state until the next boundary. For an invalid address use a dummy bit and return zero on either edge. The length instruction still returns the original length. A path that never reaches the next boundary can be assigned any existing name. It cannot be part of a designated computation.
3. At a print, stay at that node on every dummy query. Label it by the bit that would be printed. The [print instruction][exec] only appends output. Thus this preserves every designated answer even when the machine later reads more input, overwrites the register, or draws more words. The proof does not require identifying the successful inputs algorithmically.

The starting node is fixed. Unreachable layer-zero nodes can be discarded. No extra state for failure is needed because the claim preserves successful paths only. In particular, a diverging or incorrect computation can acquire a correct default answer. This direction suffices for transferring an **upper** bound on success.

## The space charge

Suppose there are $J$ input and print sites, $q$ writable registers, $s$ memory words and $w$ bits per word. At each boundary the program counter has at most $J$ choices. Each [register assignment][exec] writes only a named destination. By induction the other registers are still zero, memory beyond the allowance is zero under the space hypothesis, and output is empty before the first print. With the [empty deterministic stream][initial] there is just one possible stream value. Hence one can take

$$
W=\max(1,J\,2^{w(q+s)}).
$$

The $J$ sites fit in the bits already used by the program counter. The bound requires space only at these boundaries. The upstream [memory predicate][output] imposes it at every step. In particular the simulation does not rely on a free writable output register or a spare state for a halted answer. With no input or print sites there are no designated successes.

For a nonempty fixed list, include the unconsumed suffix. If at most $D$ words are drawn before the first print there are at most $D+1$ such suffixes. Multiplying the displayed width by this factor is sufficient. More precisely one may count only suffixes at the boundaries of successful paths. For a law on lists the simulation can be chosen separately for each list. The width and layer bounds must hold for **each** resulting program. The [advice example](../../resource-counts/Reads.md) shows why an arbitrary prearranged list with unrestricted suffix choices cannot be treated as the empty stream. A [fresh random source](../../audit-dec27/model164/README.md) has a different simulation.

## Can the extra positions all be merged?

The [earlier 15-instruction machine](../../resource-counts/Stream.lean#L5-L13) gives a test in which the stream position changes future answers **even when the complete work memory agrees**. Take $n=2m$ input bits with $m\ge1$ and load the truth table of equality of the two halves. Use the [same recursive tape](../../resource-counts/Stream.lean#L10-L13), with a marker at each split. A subtree with $h$ bits left occupies $2^{h+1}-1$ words by induction. Taking a right branch skips the left subtree and its marker, or $2^h$ words.

Just before the first read of the second half, a first half encoding $i$ has consumed $i2^{m+1}$ words. The program counter is 4. The seven registers, including the permanent zero register, contain

$$
(2m,1,m,m,i\bmod 2,0,0).
$$

Indeed the last scan, if any, ends with register 5 equal to zero, and the loop test recomputes register 3. There are only two work configurations. Yet for each first half $i$ the remaining computation accepts precisely suffix $i$. Giving two different prefixes the suffix equal to the first of them forces opposite answers. Any exact simulation preserving this order of queries therefore needs at least $2^m$ distinct nodes at that layer, even allowing arbitrary mergers of equivalent futures.

This checks the simulation with its prescribed query order. An unrestricted program can compare corresponding bits one pair at a time. The [published RAM application][ram] charges the clock and cursor, and the deterministic remark has no such tape.

## Which claim would be affected?

[Theorem 1.2][statement] bounds the average success of the branching programs themselves. Whenever the above $W\le 2^S$ and $R$ meets the theorem’s time cutoff, its success bound applies to the designated answers. Under a stream law, average first over the programs and then over inputs, or interchange these two finite averages. Since the simulated program preserves each designated success, this step needs no common instruction deadline.

The [proof of Theorem 1.2][main] averages a deterministic result. Its [fixed-advantage consequence][tradeoff] then enters [the RAM application][ram]. That application gives one layer to every instruction and budgets the stream position over all $T$ steps. This order of dependence matters. The differing resource counts in finding 40 concern the application. They cannot invalidate the main bound.

## Reproduction and limits

From this directory run the following with SOURCE set to the path of the pinned checkout.

~~~sh
python3 -B replay.py "$SOURCE"
python3 -B positions.py
~~~

The [driver](replay.py) combines the complete [pinned interpreter][initial] and [program declarations][defs] with [Reads.lean](Reads.lean). It uses Lean 4.34.1 and replaces the two-element type $\mathbb Z/2$ by Bool. The [nine reports](Reads.log) cover the silent steps, query addresses, append-only output, dummy steps, read count and the single program valid for every designated input and time. The [last theorem](Reads.lean#L185-L202) assumes a common encoding and decoding that round-trip the required configurations. The count of such configurations and application of the probabilistic theorem are by hand. No upstream project build is needed for this check.

The [finite simulation](positions.py) executes the 15 instructions through the first print for all even lengths from two through twelve. It checks the tape positions and the distinct continuation functions on every input. Compare [the results](positions.log). The argument above applies to all $m$.

We also replayed the [fixed-stream example](../../resource-counts/Stream.log) and the [earlier abstract simulation](../../audit-dec27/model164/Clip.log). Both Lean transcripts matched byte for byte.

[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Definitions.lean#L20-L42
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/tex/intro.tex#L7-L13
[ram]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Machines.lean#L126-L142
[exec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L69-L79
[output]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L91-L99
[initial]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L81-L89
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Statements.lean#L18-L25
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/LowerBound.lean#L38-L44
[tradeoff]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/LowerBound.lean#L46-L61
