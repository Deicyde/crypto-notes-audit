# Note 160 · One exponent for every legal layout

**The exponent in [Theorem 10.3(a)][theorem] can be chosen once for the paper’s generator $\Pi$.** The key is to translate its five operations before anyone chooses the word length, the number of input bits in a cell or the time bound as functions of input length. A translation specialized to each schedule would establish a weaker result.

## What a call must provide

Write $w$ for a positive integer width and $k$ for the number of bits in each input cell. A start call is legal when $1\le k\le w$ and $n\le k(2^w-1)$. This is exactly the [printed ceiling test][model], including $n=0$. The four other calls are legal on **all** words of width $w$, even if no run reaches the given state. In particular the construction may use a state or a pair $(n,k)$ that never appears under the eventual schedules.

In the [single-operation interface](Calls.lean#L5-L19), one deterministic machine takes `encode (w, tag, payload)` and produces `encode` of **one** word of width $w$. Width and tag are natural numbers in the unary tree code. The tag determines which code to read next.

| Tag | Operation | Payload | Legal inputs at positive width |
| ---: | --- | --- | --- |
| 0 | Start | Pair of binary naturals $(n,k)$ | Exactly the fitting pairs above |
| 1 | Read address | State $s$ | Every state |
| 2 | Next state | Pair of words $(s,d)$ | Every state and data word |
| 3 | Write address | State $s$ | Every state |
| 4 | Write data | State $s$ | Every state |

**Paper to tagged machine and back.** Decode the unary width, replace the operation name by its fixed tag or vice versa, and translate the indicated payload. Run the given machine once. Translate the output word back. Both conversions leave the numerical values unchanged. None needs to recognize a reachable state or evaluate a schedule. No behavior is required of the tagged machine at other tags, width zero or invalid start arguments.

**Tagged to joint.** The [joint generator](../../../audit-dec27/alt160/Legal.lean#L15-L37) takes $(w,s,d,n,k)$. Call the same tagged machine in order 0 through 4 with the payloads in the table, reinitializing it each time. Each call terminates on this domain. Store the five answers in order. Conversely, to answer a tagged call from a joint machine, set $s=d=0^w$ for start. For the remaining operations use $(n,k)=(1,1)$, legal even at width one. Use $d=0^w$ when only a state is given. Project out the requested reply. Unused arguments cannot change it because the [specification of the tuple][uniform] fixes each component as a function of its own arguments.

The joint response evaluates both write maps on the supplied state $s$. In [a RAM step][run], first read at the old state and compute the next state $s'$. Use the write address and data at **$s'$**. The [formula construction][registers] likewise applies the register maps to the result of the transition. A single reply at $s$ need not contain the two values used for that write.

## Space, including the input head

The [tree format][tree] writes a leaf as `0` and an internal node as `1` followed by the two children. [Unary $w$][numbers] therefore becomes $w$ copies of `10` followed by `0`. Binary numerals have their least significant digit first. In the digit list each zero contributes `10`, each one contributes `1100`, and the list ends with `0`. Zero has one digit. To recover a paper word, reverse the digits and pad on the left to width $w$. In the other direction strip leading zeros, retaining one digit for zero, and reverse. This changes the serialization only. The last bit of the paper’s word is still its integer value modulo two.

For a legal call, $k<2^w$ and $n<2^{2w}$. A binary numeral with at most $b$ digits takes at most $4b+1$ bits. The largest payload bound is therefore $(8w+1)+(4w+1)+1=12w+3$, allowing a node for a pair. Adding $2w+1$ for the width, at most nine bits for the tag and two tuple nodes gives at most $14w+15$ bits per tagged call. The reply takes at most $4w+1$. Even for exponential $n$, the intermediate buffers use $O(w)$ space. In the reverse direction the [joint input bound](../../../audit-dec27/alt160/Legal.lean#L54-L101) is $22w+9$. Hence the space allowance $(|\mathrm{input}|+1)^c$ of a joint machine witnessing `IsUniform` is at most $(w+1)^{6c}$ on the tuples needed for the five requests, since $22w+10\le32(w+1)\le(w+1)^6$.

A fixed number of work tapes with heads always within distance $S$ of the origin visit at most $2S+1$ cells per tape. Conversely a head moving one cell per step must visit all intervening cells. Thus polynomially many visited cells and [Lean’s bound on displacement][tapes] give equivalent polynomial-space requirements. A fixed finite tape alphabet costs a constant number of bits per symbol. The answer buffer suffices even when the original machine takes more than polynomial time, since its output is append-only. Separate tapes can hold each of the five simulations, so clearing a tape does not require a time or space bound supplied as input.

There is a subtlety if a read-only input head is allowed to move past an end of the input into unbounded blanks. Lean stops it at the end blank. Even with the freer convention, consider one uninterrupted excursion of a single input head into that blank region. Record the control state, work tapes and work heads at the first visit to each successive distance. With polynomial work space, there are at most $2^{\mathrm{poly}(w)}$ such records. If a record repeats farther out, the intervening segment can repeat translated outward forever. It sees only blanks and cannot branch on previously printed output. This contradicts halting on that call. Thus a binary counter of polynomial length can track the excursion. The argument is for one read-only input head and ordinary output. It assumes no additional uncharged storage.

## Keeping the exponent independent

1. For fixed $\Pi$, the conversion gives one joint machine on every legal tuple. A bound $C(w+1)^b$ fits $(w+1)^{b+\lceil\log_2 C\rceil}$ for $C\ge1$, since $w\ge1$. No schedule or runtime constant enters this choice.
2. [Complete the start map](../../../audit-dec27/alt160/Legal.lean#L103-L126) at positive width with its value at $(1,1)$ on illegal pairs. At width zero the sole word has value zero. This gives one [uniform extension preserving every fitting run](../../../audit-dec27/alt160/Legal.lean#L187-L209). Any two total records representing the same paper generator give the same extension. At positive widths the generator fixes every ordinary map and every legal start value. This includes the fallback pair $(1,1)$. In particular an arbitrary choice of invalid answers cannot affect its exponent.
3. In [the proof of the speedup][order], the three exponents for the formulas, the alternating game and writing a width in unary are added **before** $w(\cdot),k(\cdot),t(\cdot)$, the language or the stabilization constant are introduced. The constant is a binary field in the [description of a run][job]. Its fixed length can affect a multiplicative bound. It cannot change the chosen exponent.
4. The schedules themselves require a **time** check. Both [the paper][construct] and [Lean][typed] ask for unary input length and binary output. The [machine predicate][time] charges the entire encoded computation. Expanding or stripping the unary tree code takes linear time in $n+1$. Either direction of the binary conversion takes linear time in the output length by writing the digits on a work tape and traversing them backwards. A machine printing those digits already needs that many steps up to a constant factor. Thus the conversion preserves $O(n+t^{3/4})$. The potentially much greater cost of writing $1^{w(n)}$ is charged [inside the final simulation][charge], after the exponent has been fixed.

The conversion between external tapes and the tagged tree code is a written argument. The Lean checks start with a machine on encoded tuples. The transfer preserves the [three constructibility hypotheses][statement]. It gives no such transfer for a generator promised only on reachable states.

[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L33-L40
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L7-L29
[run]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L139-L158
[registers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Formula.lean#L16-L34
[uniform]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L110-L137
[tree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L17-L36
[numbers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L98-L147
[tapes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/TuringMachine.lean#L41-L77
[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Speedup.lean#L71-L81
[job]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Speedup.lean#L21-L52
[construct]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/alternating.tex#L5-L17
[typed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L17-L19
[charge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Speedup.lean#L94-L109
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Statements.lean#L43-L48
[time]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/PolyTime.lean#L17-L21
