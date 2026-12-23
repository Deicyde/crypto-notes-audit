# Note 164 — why the stream position matters to a read lower bound

**Finding #40 reaches the actual hard function if one changes two resource counts together.** One fixed 15-instruction machine can compute *any* Boolean function of $n$ bits in exactly $n$ input reads, with seven logarithmic-size registers and no data memory, given an arbitrary prearranged stream whose position is free. The stream is chosen before the input. We verified this in Lean against the pinned RAM interpreter.

**No published lower bound is refuted.** The [paper's RAM remark](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/tex/intro.tex#L9-L13) counts input reads and work memory. The [formal RAM theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Machines.lean#L126-L142) counts instructions and also charges for the stream position, as [disclosed](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/README.md#L34-L39). Its law on lists of words need not supply fresh independent randomness. The construction exploits this freedom. It is an advice stream, outside the ordinary interpretation of fresh coins. The [branching-program theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Statements.lean#L18-L25) counts one bit per layer and bounds the width of **every** program in the support.

## The exact variant that fails

Let $R$ count input instructions and allow any number of intervening instructions. Replace “outputs by step $T$” with “halts with that output after at most $R$ input reads”. Keep the arbitrary input-independent stream law but substitute $R$ for $T$ also in the space condition and conclusion of `ram_time`. The proposed implication, with the original success requirement of at least $2/3$ on every input, would be

$$
a(R+1)2^{w(s+a)}\le2^S,\qquad 1\le S\le cn
\quad\Longrightarrow\quad R\ge n\log_2(n/S)/1000 .
$$

This is false for **every** fixed $c>0$ and program-dependent constant $a$. It fails even with success one for the particular product in Theorem 1.2, in any fixed basis at each length. We use $n=5N$, the natural order of all input bits, $s=0$, $w=\lceil\log_2(n+2)\rceil$, $R=n$, and $S=O(\log n)$ large enough for the modified space inequality. For all sufficiently large $N$, $n/S>2^{1000}$ and the proposed right-hand side is strictly larger than $n$.

For a numerical check use $N=2^{1024}$. The [source's choice of $a$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Machines.lean#L47-L56) for our program is $3(15+70+1)=258$. Taking $w=1027$, $S=266001$ satisfies the modified space condition and $2^{1008}<n/S<2^{1009}$. This is arithmetic on the parameters. No truth table of that size was allocated.

## How one stream serves all inputs of a length

The [instruction set](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L29-L62) has a `draw` instruction that [consumes a word](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L69-L89). A stream law concentrated on a single list is allowed. For each $n$ and truth table $f$, arrange a full binary decision tree in the following order.

* A leaf for string $x$ contains the word $n+f(x)$.
* A node at depth $i<n$ contains its left subtree, the single marker $i$, then its right subtree.

The resulting stream has $2^{n+1}-1$ words. At depth $i$, read input bit $i$. For zero, stay at the start of the left subtree. For one, draw through the first marker $i$. All words in the left subtree are strictly larger, so the next word starts the right subtree. After the last bit draw the leaf, subtract $n$ and output the result. The program counter needs four bits. No instruction accesses data memory. In the interpreter, [`UsesSpace`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L91-L99) counts only that memory.

Let $j$ be the integer encoded by $x$ with the first bit most significant. Leaves and markers alternate, so exactly $2j$ words have been consumed before the leaf. The cursor has $2^n$ possible values at that point. The [program](Stream.lean#L5-L13) takes $7+6n+8j-\operatorname{popcount}(x)$ steps. The two setup and five terminal instructions contribute seven, each bit costs six instructions before scanning, and each scanned word costs four except for the final marker of each scan, which saves one. The maximum is $8\cdot2^n+5n-1$. The real step and space conditions therefore exclude this example.

Even uniform marginals or bounded independence of the stream words would not suffice in the modified model. For any fixed $h$, encode each word by $h$ fresh independent uniform words and one extra word making the XOR of the block the intended word. Any $h$ positions are jointly uniform, yet the program can reconstruct the original tape one block at a time. This observation uses a modified decoder. The Lean check covers the unmasked program.

## Recovering a genuine read lower bound

Keep $R$ as the read budget and separately bound the number of draws on successful runs by $D$. The following simulation works with the [same arbitrary stream laws](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Machines.lean#L126-L139). In the space condition one may replace $T+1$ by **$D+1$**, irrespective of how many arithmetic steps intervene. Then the conclusion holds with **$R$** on the right. In particular one can also keep the original space condition with a step budget $T$ and obtain a read lower bound because $D\le T$.

Fix the stream. The [source configuration count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Machines.lean#L47-L70) allows at most $a(D+1)2^{w(s+a)}$ states, including the program counter, registers, memory, position on the stream and empty or one-bit output. The [output is append-only](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Machines.lean#L98-L116), so the output prefix on every successful path fits this encoding. Compress the initial computation and each transition after an input instruction through all intervening internal instructions until the next input instruction or halt. For this fixed stream and input length those internal transitions depend only on the encoded configuration. If the run leaves the allowed states or never reaches another event, choose an arbitrary existing state. Such a transition cannot occur on a designated successful run. Pad halts with dummy reads and use the input instruction's address as the next query, with a dummy query and answer zero for an invalid address. This gives $R$ layers without a clock for internal steps. Averaging over the original streams gives a distribution on these programs preserving at least the specified success probability on each input. Apply [Theorem 1.2 and its success corollary](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/LowerBound.lean#L40-L70).

For empty streams the cursor has only one state. For fresh independent identically distributed words with no observable exhaustion it can also be omitted. In that model each collapsed transition has a fixed probability law conditional on the configuration and the queried bit. Sample the initial state and, independently at each layer for every state and bit, a transition from this law. Each fixed input then sees the correct path law after invalid or diverging paths are sent to defaults. A finite random tape ending in a detectable run of zeros needs separate treatment if exhaustion can occur.

**Quantitative consequence for the paper's function.** If $R\le Cn$ for a fixed $C\ge1$ and success is at least $2/3$ on every input, the simulated space must exceed $n2^{-1000C}$ for large $n$. Otherwise the [explicit theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Statements.lean#L18-L25) applies and gives success below $2/3$. Taking the ceiling of the log of the configuration count, for a fixed machine with $w(s+a)=O(\log n)$ this forces

$$
\log_2(D+1)>n2^{-1000C}-O(\log n).
$$

Consequently the required worst-case draw budget in the free-cursor advice model is exponential in $n$, in the sense of $2^{\Theta(n)}$. The construction supplies the upper bound. With polynomially many draws and logarithmic other memory, the usual $\Omega(n\log n)$ read bound survives.

## Even the expected number of draws must be exponential

The preceding conclusion might appear to depend on a rare outlier. In fact the same proof gives a tail bound. Take a uniform input and the original independent choice of stream, and assume a fixed machine with $w(s+a)=O(\log n)$. Let $C\ge1$ be fixed and put

$$
S_* = n 2^{-1000 C},\qquad A=a 2^{w(s+a)},\qquad
D_0=\left\lfloor 2^{S_*}/A \right\rfloor-1.
$$

Take $n$ large enough that $S_*\ge1$ and $D_0\ge0$. Keep only runs that halt with the right answer using at most $Cn$ reads, at most $D_0$ draws, and the stated memory. They need no joint worst-case clock. The same compression preserves every such run in a branching program of space at most $S_*$ and at most $\lfloor Cn\rfloor$ layers. At the final layer any state still requesting input can be given a default answer. The theorem bounds the probability of these retained runs by

$$
1/2+\exp(-2^{1000 C/3}).
$$

If the probability of a correct answer within the read and memory limits alone is at least $2/3$, then at least $1/6-\exp(-2^{1000 C/3})$ of all input and stream pairs are **successful within those limits and consume at least** $D_0+1$ **words**. That is a positive constant fraction. Even counting failures as zero, the expected number of draws is $2^{\Omega(n)}$. The tree program gives an upper bound of $2^n$ on the mean for uniform inputs, since the exact draw count is $2j+1$.

## Checks and limits

* Run `python3 -B replay.py /path/to/crypto-notes`. The [driver](replay.py) reads the pinned interpreter from Git and uses Lean 4.34.1 and Std. [`lookup_reads`](Stream.lean#L238-L257) proves the stream length, that one stream works for every input of the given length, zero data memory, correct output and exactly $n$ executions of the only input instruction. The [log](Stream.log) lists the three standard axioms. This is a separate proof using the upstream interpreter.
* Run `python3 -B simulation.py`. The [checker](simulation.py) verifies exact step and draw counts, every truth table through length three, the actual product on all inputs of lengths five and ten, and the large-parameter arithmetic. See the [output](simulation.log). The general simulation, step formula and draw-budget consequence are written arguments.
