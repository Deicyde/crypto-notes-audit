# Note 160 · Can a very wide word break the simulation time bound?

**No.** The [paper][statement] permits constant running time and very large words simultaneously. For example, $t=2$, $w=2^n$ and one input bit per cell meet the layout and timing requirements. The [constructors][construct] write numbers in binary, so this width takes only $n+1$ digits to describe. Expanding it to unary would exceed the constructor budget. The simulation pays for expansion separately. A second argument below covers this entire regime without the fast formula construction.

## Where the exponent is fixed

Let $c$ be the stabilization constant, $B=ct+c$ the step at which we sample the answer, and $S=w+\lfloor\log_2 t\rfloor$. The [formal theorem][claim] chooses its exponent **before** the width, packing, clock and language. Three details are essential.

1. The [memory recurrence][step] reads at the address of the old state, then writes the data and address of the new state. The [simulation][representation] encodes the state and its three associated fields as registers. Padded input cells are [checked bit by bit][input]. A processor call can itself take longer than any polynomial in $w$. The [graph test][graph] retains one more output bit than the proposed answer and checks the final bounded configuration by [recursive reachability][reach]. The [five-answer check][five] bounds the size for **all** guessed words and replies. A bad guess cannot lengthen a path beyond that bound.
2. One [formula family][job] works for every job, including every $c$. Its code contains unary $w$ and binary $n,k,t,c$, where $k$ is the number of input bits per cell. To bound its size $s$, let $\ell(z)$ denote the number of binary digits, counting one for zero. A [binary field](../../../audit-dec27/alt160/Legal.lean#L39-L49) costs at most $4\ell(z)+1$ and there are four pairing nodes. As $n\le k(2^w-1)<2^{2w}$ and $k<2^w$, we obtain
   $$
   s\le 14w+4\lfloor\log_2 t\rfloor+4\ell(c)+13.
   $$
   Thus $s=O_c(S)$. The multiplicative constant can depend on $c$ without changing the exponent.
3. With [the formal phase count][phases] $H=(c+1)(\lfloor t^{1/4}\rfloor+1)$, we have $B<H^4$ and $H^3\le 8(c+1)^3t^{3/4}$. The [formula construction][formula] supplies an exponent $a_1$ and the [alternating evaluation][game] supplies $a_2$. Apart from input access and constructing the job, the path cost is bounded up to fixed factors by
   $$
   s^{a_2}(Hs^{a_1}+1)+H^3s^{a_1}\le 3H^3s^{a_1+a_2}.
   $$
   The [last proof][last] adds the exponent $a_3$ for expanding binary $w$ to unary. It selects $a_1+a_2+a_3$ before introducing the schedules or $c$. Since $w+1\le S$, the expansion fits. The cost of reading the input enters additively.

The same order of choices works for a generator specified on legal inputs only. First fix [one extension](../../../audit-dec27/alt160/Legal.lean#L187-L210) from that generator. It works at every fitting layout and has the same legal runs. No extension is chosen after the schedules are known.

## Independent check when $t\le S^4$

Guess a record of exactly $B$ steps on a work tape, using fixed-width fields. Include the initial state and, at each step, the read address, word read, new state, write address and word written. Require an accepting last bit. Only after committing to the whole record, branch universally to check one of the following conditions, at any applicable index. Unused indices in the binary selection tree accept.

* The start value and each processor call are correct. Check one call using polynomial space converted to alternating polynomial time, as in [the paper’s map check][calls]. Its arguments have $O(w)$ bits, including the length at the start. All guessed states are legal words.
* Each read agrees with the most recent write to its address **strictly before** that step. Scan the earlier records, saving the last match. If there is none, check the initial cell instead. A non-input address gives zero. For an input cell, compute the offset before moving the input head, read the available bits and check the padding. Moving to an offset of at most $n$ takes $O(n+S)$ time using a binary countdown with its low end at the head between decrements. The total number of borrow positions visited in $n$ decrements is at most $\sum_{j\ge1}\lfloor n/2^j\rfloor\le n$.

Every read and transition is forced in order, so induction gives the unique actual run. This includes $B=0$, where only the initial state and output are relevant. A branch needs at most a constant number of scans of the record, one map verification or one initial cell check. Indices and counters take $O_c(S)$ bits. No branch makes a separate input scan for each RAM step. Including the three binary constructors, there is a fixed $b$ depending only on the processor and the simulation routines such that every path takes

$$
O(n+tS^b)\subseteq O(n+t^{3/4}S^{b+1})\qquad(t\le S^4).
$$

Here the implicit constants can depend on $c$ and the particular constructors. The inclusion follows by multiplying $t^{1/4}\le S$ by $t^{3/4}S^b$. The test $t\le S^4$ is computable from the binary parameters in polynomial time in $S$. This second proof applies in particular whenever $w\ge t^{1/4}$. The general result above covers the remaining lengths.

## Reproduction

Run `python3 -I -B record.py` and compare [record.log](record.log). The [script](record.py) checks every one-bit processor table at a fixed length, every legal input, and all three-step state and read-data histories. Addresses and writes are determined by the states. Exactly one of 128 histories survives in each of 6,144 cases, matching a separate mutable-memory simulation. It also checks the size, phase and cost inequalities at 42,824 parameter choices including full memory, large constants and both sides of fourth powers. These are finite checks. The general estimates and the independent argument are written proofs. This review traces the pinned Lean sources without rebuilding them.

[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L33-L40
[construct]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L17-L19
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Statements.lean#L43-L49
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L139-L158
[representation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Formula.lean#L16-L40
[input]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Formula.lean#L65-L84
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/PolySpace.lean#L34-L71
[reach]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Savitch.lean#L133-L154
[five]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Instructions.lean#L90-L111
[job]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Speedup.lean#L21-L55
[phases]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Speedup/Time.lean#L59-L89
[formula]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Formula.lean#L112-L141
[game]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Speedup/Time.lean#L16-L29
[last]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Speedup.lean#L59-L116
[calls]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L111-L116
