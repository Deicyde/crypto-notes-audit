# Note 160 · The time bound is independent of the two layout bounds

**Theorem 10.3(a) needs its hypothesis about computing the running time.** Even a computable nondecreasing bound $t(n)\ge\max(2,n)$ can fail in its place. Both layout functions in this test are computable in linear time. The processor can ignore the input bits. Nothing here refutes the [printed theorem][paper] or the [formal statement][lean]. Both require all three functions to be computed in time $O(n+\lceil t(n)^{3/4}\rceil)$. The larger alternating-time budget is a separate conclusion.

This example relies on **stabilization**. The RAM's answer must be correct at every time past a deadline. It need never indicate when it is finished. An alternating decider has a different obligation. Every branch must actually halt within its deadline. These requirements are explicit in [Definition 10.2][ram], [RAM.Decides][stable] and [ATIME][atime]. The previous [input-packing example](../../note-160-layout/Effective.md) leaves the running time fixed. This test fixes the layout and varies only the time bound.

## A computable clock

Let $p_0=4$, $d_j=2^{2(p_j+2)^8+1}$ and $p_{j+1}=2d_j$. Assign a finite alternating machine $Z_j$ to each stage. Use the [existing table enumeration](../../note-160-layout/Effective.lean#L19-L124) with index equal to the number of trailing zeros of $j$, using zero at $j=0$. Every machine recurs arbitrarily late.

At length $n=p_j$, evaluate $Z_j$ on $0^n$ to depth $n^3$. Use the ordinary existential and universal rules, counting nonterminal leaves at the cutoff as false. Call the Boolean result $b_j$. A true result implies actual acceptance even if some branches never halt. If all paths halt within the cutoff, the answer is exact.

The language $L$ contains every string except those whose length is a stage $p_j$ with $b_j$ true. Put

$$
t(n)=\max\big(\{2,n\}\cup\{d_i:p_i\le n,\ b_i=\mathrm{true}\}\big).
$$

This is a finite computation and a nondecreasing function of $n$. At stage $p_j$ there are two cases.

* If $b_j$ is false, the answer is yes. All previous deadlines are at most $p_j$, so $t(p_j)=p_j$.
* If $b_j$ is true, the answer is no. The deadline is the much larger $d_j$.

The clock has no external information. It can even be computed in polynomial space on a unary input. Iterate stage lengths up to $n$, compute the bounded tests by depth-first search, and retain the largest requested deadline in binary. Its bit length is at most $2(n+2)^8+2$. Stop iterating once the next stage exceeds $n$.

## Why no exponent works

Suppose one alternating decider meets the proposed bound for some fixed exponent $a$. Use $w(n)=32\lfloor\log_2 n\rfloor+32$ with $w(0)=32$ and one input bit per cell. Choose a sufficiently late stage assigned to this very machine. On $x=0^n$ consider both possibilities.

1. If the bounded test accepts, the machine accepts $x$ even under its unbounded semantics. But $x$ is excluded from $L$. No running-time assertion on this branch is required.
2. Otherwise $x$ belongs to $L$ and $t(n)=n$. For all sufficiently large $n$, $(w(n)+\log_2 n)^a\le n$. Thus the theorem's precise rounded budget is at most $n+n^2$. Even with the machine's multiplicative and additive constants, every path must halt by $n^3$. Its correct answer must be yes, contradicting the bounded test.

This proves exclusion for every $a$. It uses just one string per stage and needs fast termination only on members at the selected stages. The [actual proof of the simulation][uses] uses the constructibility hypotheses before evaluating the RAM.

## A direct obstruction to computing the clock

We can also rule out a fast time constructor without the RAM or its simulation theorem. The spacing was chosen for a reason. Each $p_j$ is a power of two with an even exponent, and each $d_j$ a power of two with an odd exponent. In the [actual encoding][coding], the output for $2^e$ is a list of $e$ false bits followed by one true bit, encoded as a tree of length $2e+5$. That length is one modulo four in the first case and three modulo four in the second.

Take any proposed clock generator $M$ and time constant $c$. Use the [earlier step-for-step simulation](../../note-160-layout/Constructor.lean#L173-L266) to form an alternating machine that feeds $M$ the unary encoding of the input length. It accepts if the output length at termination is one modulo four. For any cutoff, take a later stage assigned to this machine where the diagonal conclusion holds.

If $M$ produced the correct output within its allowance there, the machine would give the correct answer at that stage. On the yes branch the constructor budget including constants is at most $2cn+c$, smaller than $n^3$ at the chosen large stage. These are precisely the two properties ruled out by the diagonal. Consequently **each proposed constructor misses its deadline or gives the wrong output at arbitrarily large stage lengths**, even though the clock is nondecreasing and computable in polynomial space.

## A single uniform RAM producing the signal

Here is the implementation argument for the processor premise of the Lean check.

Initialize the low state bit to one and keep it one during the entire calculation. Recover the stage index, if present, by iterating the displayed recurrence with values capped at $n+1$. In computing a power of two, compare the exponent to the bit length of $n$ before shifting. Outside the stages keep the answer one forever. At a stage evaluate the bounded tree. Switch the bit permanently to zero **only** upon obtaining a true result.

The following details bound the resources of this particular implementation.

* The finite decoder uses nested inverse pairings. Its tree of choices may be handled by following the selected indices. The stage index is at most $n$ and the numerical machine index is at most $\lfloor\log_2 n\rfloor$ for $n\ge2$. Unpairing never increases either component. The decoded number of tapes is therefore at most $\log_2 n$, and the state count is at most $1+\log_2 n$. Even writing out all entries for the tape observations takes at most a polynomial number of cells, since $3^{\log_2 n}<n^2$.
* At depth $n^3$, one configuration needs the state, head positions and at most $2n^3+1$ cells per work tape. A stack of at most $n^3+1$ such configurations, with two branch flags per level, uses $O(n^6\log n)$ cells. The simulated input is always zeros and is supplied by position. A deterministic traversal takes $2^{n^3}$ times a polynomial in $n$, hence at most $c d_j+c$ for one fixed $c$. The bit remains correct from the start when the test is false, regardless of this traversal time.
* For an explicit storage convention, perform that deterministic algorithm on a single work tape with a finite alphabet. Multiple tracks can be scanned serially with polynomial overhead per visited tree node. Store the successive cells beyond a left-end marker at $n+1$, so the simulation never enters the input. Address zero is a scratch cell. Keep the work head, finite control and reserved answer bit in the RAM state. Initialize a binary copy of $n$ on the blank work tape using the processor's start argument. A transition reads the current symbol, carries the write address and new symbol in the next state, and moves the head. This is the [read, update, then write order][run]. Bounds of order $n^8$ on tape addresses leave room for the head, saved write address and setup information within $32\lfloor\log_2 n\rfloor+32$ bits for all sufficiently large $n$. The setup copy of $n$ can be discarded once the tape is initialized. Hard-code the finitely many smaller answers in the start map, with stationary states. All five maps are fixed bit operations, finite lookups and arithmetic on words. Use stationary defaults on invalid encodings and perform address arithmetic modulo $2^w$ where necessary. This gives the required [polynomial-space instruction generator][uniform] on its whole domain. The actual computation never needs an overflowing address.

Neither $t$ nor the results of any unbounded family of tests are supplied to the processor. The ordinary word-RAM corollary about halting programs and the QBF result in part (b) are unaffected.

## Verification and limits

Use absolute paths and Lean 4.34.1.

~~~sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build SizeDepth.RAM.Textbook SizeDepth.RAM.Speedup Shared.LinearAlgebra.Logb
lake env sh "$AUDIT/audit-dec27/time160/replay.sh" "$SOURCE" > fresh.log
diff -u "$AUDIT/audit-dec27/time160/verified.log" fresh.log
~~~

[Time.lean](Time.lean) uses the source's alternating semantics, RAM model, rounded budget and simulation theorem. It proves the stage and clock facts, one-sided soundness of the bounded evaluator, the diagonal result and exclusion from every stated alternating time class **without any RAM premise**. It verifies input fit and the two layout constructors. The last two results derive the original decision predicate from the signal invariant and rule out a fast clock constructor given a uniform processor with that invariant. [Direct.lean](Direct.lean) separately proves the clock obstruction at arbitrarily large lengths with no processor or simulation premise. The implementation of that processor and the polynomial-space algorithm for the clock above are written arguments. No compiled RAM program or formal derivation of its five maps is claimed.

[replay.sh](replay.sh) recompiles the earlier evaluator and the unary-input simulator, compares both outputs to the previous log, then checks [19 new axiom reports](expected.log) in a fresh directory. The upstream imports use the pinned build. For the two older audit files the runner retains their original linter setting to accommodate deprecated tactic names. Both new files use the default linters, with warnings treated as errors throughout.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L33-L40
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Statements.lean#L44-L49
[ram]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L22-L31
[stable]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L152-L158
[atime]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L65-L81
[uniform]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L113-L137
[run]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L137-L150
[uses]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Speedup.lean#L73-L101
[coding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L132-L145
