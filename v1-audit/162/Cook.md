# Note 162 · Does Theorem 7.1 cover Cook and Reckhow's RAM?

**Yes, with a constant factor in time.** The [paper][intro] extends its [space upper bound and time lower bound][statement] to the [1973 logarithmic-cost model][inclusion]. The [formalization][scope] leaves the passage from that model to its own instructions unproved. We checked the original cost table and proved a compiler bound of **nine times the source time** for binary decision runs. This supplies the instruction-level implication that the paper needs.

## The costly case is an indirect read

Compare [Cook and Reckhow, pp. 355–357, Table I][source] with [Lean's instruction costs][costs]. On a load into register $i$ through register $j$, the second summand in the printed table is $l(X_j)$, charging the **pointer**. We checked this subscript on the enlarged scan. Replacing it by $i$ would remove the very charge that pays for a long address. For example, if $i$ holds zero, $j$ holds $2^m$ and the pointed-to register holds zero, the actual source charge is $1+m$ for $m\ge1$. Lean charges $m+2$. A charge using the old destination would give just two.

For any signed integer $z$ the paper's logarithmic cost is
$$
l(z)=\max(1,\operatorname{bits}(\max(|z|-1,0))),
$$
where zero has zero bits. Thus $\operatorname{bits}(|z|)\le l(z)+1$. The other operations also have enough budget. The two summands for an indirect store pay for the pointer and the value stored. The digits of the old destination need never be read. Direct constants cost one regardless of their magnitude in both models. Each read of input 1 or 2 or the end marker 0 costs one.

## A translation of every successful run

Number lines from zero. Take the prefix up to and including the answer printed by a recognizer, 1 for acceptance or 2 for rejection. All registers start at zero. A negative indirect address would have halted the source before the answer, so every write in this prefix is to a nonnegative address. Keep all register numbers unchanged. This leaves register $-1$ available in the [target machine][exec].

Translate source line $j$ to three instructions starting at $3j$.

* On an ordinary line first test register $-1$ twice for positivity. Both branches fall through. Execute the original operation, multiplying the target of a conditional jump by three. The two tests cost one each. Including those tests, each block costs at most six times the source charge.
* On a print of register $r$, set register $-1$ to two. Put $2-X_r$ in register zero, then jump on the positive scratch register to the end of the translated program. This works even when $r=0$, since subtraction reads the old value. The three costs are 1, either 4 or 5, and 3. The source charge is one.

Consequently the target halts with register zero positive exactly on acceptance. Any extra time between the source's answer and its halt increases the budget. We use the binary decision convention of the cited definition. This translation concerns recognizers that print their answer, with no prior output stream to preserve.

What if earlier prints are allowed and only the last one counts? There is still a constant-factor translation by hand. Keep $2-X_r$ in a private negative register on each print and copy it to register zero on exit. Reserve separate negative registers for zero, a positive jump flag and scratch. Before either indirect operation, negate its pointer into scratch and branch to the exit if positive. This guard costs a constant times the pointer charge. If the final illegal operation is uncharged, the guard can still be paid once from the earlier run. After $j$ steps the largest magnitude is at most $C2^j$, where $C\ge2$ bounds the program constants, so the final guard costs $O(j+1)$. The last print pays for the final copy. This variant needs no bound of nine.

The [Lean check](Cook.lean) represents ordinary lines by the identical integer operations on the shared part of the two models and represents PRINT by a register number. **Reports** records the prefix with its own source cost and verifies nonnegative write destinations. It permits extra runs, for instance reads at negative addresses. Valid source prefixes form a subset. **ordinary** preserves memory, input position and the tripled control location. **preserve** proves that the scratch register remains free. **output** handles the final sign test. **simulate** composes the blocks, and **transfer** concludes the upstream [Decides predicate][decides] for a single compiled program at all input lengths.

## Both theorem directions

For a source bound $t(n)\ge n$, apply the [formal simulation][result] with $9t(n)$. The constant in the power and the additive constant inside the logarithm preserve $O(t^{2/3}\log^2 t)$ as $n$ grows. In the other direction, the same compiler takes any hypothetical $O(n^{3/2-\varepsilon})$ source recognizer for the hard language to a target decider with the same exponent, contradicting the [formal lower bound][lower]. The two transfers need only this one direction of simulation. The [trie implementation][trie] also avoids any issue with identifying signed addresses modulo a prime.

## Replay and limits

In the pinned Note 17 Lean environment, run the following and compare [the seven axiom reports](Cook.log).

    lake env bash /path/to/162/replay.sh /path/to/crypto-notes

The [runner](replay.sh) extracts the pinned language type and the instruction, execution and decision definitions. It narrows the imports and drops an unused namespace opening. It uses Lean 4.34.1 and treats warnings as errors. The correspondence with the 1973 table, the validity of the prefix under that paper's halting convention, and the final asymptotic deductions are by hand. We did not rebuild the upstream simulation.

[source]: https://www.cs.utoronto.ca/~sacook/homepage/rams.pdf#page=3
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/tex/intro.tex#L1-L2
[scope]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/README.md#L41-L46
[costs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LogarithmicCost/Statement.lean#L14-L35
[exec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LogarithmicCost/Statement.lean#L37-L65
[decides]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LogarithmicCost/Statement.lean#L67-L71
[result]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LogarithmicCost.lean#L58-L70
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LogarithmicCost.lean#L96-L99
[trie]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LogarithmicCost.lean#L8-L15
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/tex/languages.tex#L32-L36
[inclusion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/tex/languages.tex#L74
