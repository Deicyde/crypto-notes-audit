# Note 163 · Can the strict exponent inequality be closed?

**The strict inequality is necessary for the general transfer with exact time budgets.** It can fail at equality even when both exponents are positive, the polylogarithmic factor is the constant 16, the space bound has slack and every charge is positive. This tests the general principle in the [earlier review](../../v1-audit/163/Review.md). It leaves the [printed strict range][paper] and the [formal SAT results][theorems] intact.

## The distinction

The [simulation argument][argument] starts with an algorithm taking at most $n^c$ time and $n^e$ space. The RAM pays an extra factor of space to the power $k$, times a polylogarithm. At $ke<\min(E,C-c)$ there is room to absorb that factor's polylogarithmic part and constants into the target time $n^C$ and space $n^E$. At equality the argument no longer works. Does the transfer itself still hold for arbitrary problems?

Take $c=e=1/2$, $k=C=E=1$. Then $ke=C-c=1/2<E$. The problem asks whether at least one input bit is one. Use a deterministic model with a single program, whose time and space are both $u=\max(1,\lfloor\sqrt{n}\rfloor)$. This is an abstract [model in the source's sense][model]. For intuition, one parallel step can take the OR of up to four blocks of $u$ read-only bits and the running answer. The formal model simply specifies the total charges and the answer. The inequality $n<(u+1)^2\le 4u^2$ gives room. For every positive length both charges fit $n^{1/2}$.

## Both directions checked

The [scan](Space.lean) on the original [RAM][ram] initializes the length and a constant, then works backward. For each bit it tests for exhaustion, decrements the index, reads the bit and branches. It halts at a one or at the end. [All runs](Time.lean) reach their answer within $4n+3$ steps. They touch only three registers, with values bounded by $n+2$. For any reported costs $T,s\ge u$ this fits time $16Ts$ and space $16s$. For time use $n<(u+1)^2\le 4Ts$ and integrality. For space use $u+1\le 2^s$ and $n+2<2^{16s}$. The [simulation proof](Edge.lean) covers the literal product, the minimum-one convention and the [formal added units][units]. The [definition of a polylogarithmic bound][poly] permits the constant 16.

Yet no RAM program answers every sufficiently long input in at most $n$ steps, even with unrestricted space. On an all-zero input of positive length $n$, at least one position is unread after $n-1$ instructions. Change that bit only. The entire state through step $n-1$ is unchanged. The last instruction can read the changed bit, but a read always advances to the next instruction. It cannot also branch on the result. Thus both runs have the same program counter at time $n$. A halted computation stays at its halt instruction, so correct answers by time $n$ would force two different halt instructions at that same address. The [lower bound](Lower.lean) checks this for every positive length.

Consequently the general implication at equality is false. This uses the exact leading constant in [SolvesIn][model]. With a big-O linear time allowance the scan itself works. This example uses a different problem from SAT and does not decide the SAT endpoint. It also avoids the zero-space issue in [finding 103](../unit163/README.md).

## Replay and limits

From the audit root, with Lean 4.34.1 and the pinned Mathlib dependencies on the search path, run `sh audit-dec27/edge163/replay.sh /path/to/crypto-notes`. The [extractor](extract.py) copies the upstream definitions verbatim and checks the hashes of the two reused audit files. It uses the fixed-exponent predicate from [Rate.lean](../../v1-audit/163/Rate.lean) and the trace lemmas from [Normalize.lean](../word163/Normalize.lean). The runner checks [17 dependency reports](expected.log) with warnings as errors. The parallel interpretation is illustrative. Both the simulation and impossibility results use the source RAM semantics. This is a targeted comparison, without a full project build.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/appendices.tex#L31-L33
[theorems]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Statements.lean#L12-L37
[argument]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Models/SimulatedByRAM.lean#L11-L34
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/RAM.lean#L7-L25
[ram]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/RAM.lean#L27-L111
[units]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/OtherModels.lean#L130-L136
[poly]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/LinearAlgebra/Definitions/Growth.lean#L15-L16
