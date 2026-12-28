# Note 160 · Does the processor in the paper meet the hypotheses of the formal speedup?

**Both parts of Theorem 10.3 hold for a single machine that answers only the five kinds of legal requests in the paper.** We proved in Lean that one exponent works for every legal choice of word length, input packing and time bound for that machine. Its behavior on an invalid request can be completely unspecified.

This matters because the [paper][calls] asks the processor for **one operation at a time**. A request for the next state contains the state and a data word. It supplies neither the input length nor the number of bits per cell. A start request supplies those two numbers only when the input fits. [Lean][record] instead asks for all five answers together on **every** tuple, even where no legal start is possible. Directly applying the formal theorem to an arbitrary way of filling in missing answers can fail.

## An actual failure of the direct application

[Control.lean](Control.lean) uses a machine with three states and no work tapes. It emits the tree code `100` for zero in three steps on every input. The same machine answers each individual request at every positive word width. All five legal maps are constant zero.

At width one with one bit per cell there is only one nonzero address. Length one fits. Length two does not. Two total processor records can agree on every legal call and return different start states for length two. The proof `different` exhibits both and proves that every fitting run agrees at every step, including its memory contents.

A completion need not meet the formal hypothesis. Choose a set of nonnegative integers and use its membership bit at the invalid start requests with width one, one bit per cell and length $i+2$. Distinct sets give distinct required outputs. A halted machine has only one output on each input, and there are only countably many machine descriptions. The proof `strict_single` gives a completion that has **no** uniform machine in the sense of the original Lean definition. Its legal operations still come from the same three-state generator. This is an existence proof. The differing pair alone does not prove that stronger claim.

## The missing implication and its repair

1. [Promise.lean](Promise.lean) starts from the five required domains with no total processor record. It proves that these requirements are equivalent to having a record agreeing with the generator on every legal query. No behavior on invalid input must be computed to make this choice.
2. [Calls.lean](Calls.lean) obtains all five answers by running the same machine on five separately encoded requests, then packages them in the prescribed order. For a positive width and invalid initial parameters it uses the legal pair $(1,1)$, leaving the state and data unchanged. At width zero the word type has only one element. The resulting total processor satisfies the original `IsUniform` premise. The [encoding argument](Encoding.md) addresses the separate issue of translating the paper’s tape conventions to these calls.
3. [Transfer.lean](Transfer.lean) proves that two records for the same generator agree at every legal step, even if their space certificates differ. Thus we can fix **one** uniform representative before choosing any schedules. Applying the [speedup][speed] to this representative gives a single exponent $a$ for the bound

$$
O\!\left(n+t^{3/4}(w+\log_2 t)^a\right).
$$

The proof `fixed_exponent` quantifies over the generator first, then the exponent, then the processor record, its space certificate, the three schedules and the language. Multiplicative time constants may still depend on the particular simulation. [The second part][lower] follows from the same equality of runs, retaining the bound on word growth and constructibility of both layout functions.

This closes the processor-domain question left by the [earlier joint-call analysis](../../../audit-dec27/alt160/README.md). The [introduction][intro] and the [numbered theorem][theorem] differ about specifying the input layout. The earlier [finding 73](../../../note-160/README.md) still applies. Nothing in this proof removes the hypotheses about computing the layout or the clock. The generator must work on all legal states, including states that a given execution never reaches.

## Checking the time charged

* [Large words and small running times](Cost.md) checks the formal job size and the three exponents. It also gives a separate simulation using a proposed history when $t\le(w+\lfloor\log_2t\rfloor)^4$. Even a width of $2^n$ at constant time is covered.
* [The field calculation](Simulation.md) tests a tempting use of an estimate from the circuit proof. The estimate $L\le h$ already fails at $n=w=1,t=2$ for the RAM parameters. A path can visit every phase. Repeated full scans of the inverse tape would be too expensive, but accessing an entry of that tape ends the path. The printed simulation avoids the extra scans.

## Evidence and limits

The [collector](collect.py) takes both original theorem files from the [pinned revision][pin]. It includes the domain test, code length bounds, legal fallback and machine conversion from the [earlier proof](../../../audit-dec27/alt160/Legal.lean). It leaves out the prior joint-generator hypothesis and both of its transfer results. The [dependency check](Trace.lean) verifies their absence and prints selected declarations reached by following proof bodies within the SizeDepth namespace. The [transcript](Full.log) includes the propositions, traces and 37 axiom reports. All use only propositional extensionality, classical choice and quotient soundness. The speedup trace reaches the job size and unary conversion bounds. The QBF trace follows the proof by composition and does not invoke the final speedup theorem as a separate step.

From this directory run `sh replay.sh /path/to/crypto-notes` with Python 3.10 or later, Lean 4.34.1 and an absolute `LEAN_PATH` for the pinned SizeDepth, Shared and Mathlib dependencies. The [script](replay.sh) compares the Lean transcript and both Python logs. We recompiled the two upstream theorem files and the additional proofs, reusing compiled imports. We did not rebuild every dependency. The external tape conversion and independent time estimates are written proofs. Finite tests check the specific parameter and history calculations.
[calls]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L7-L29
[record]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L110-L159
[speed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Speedup.lean#L71-L118
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/LowerBound.lean#L143-L174
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/intro.tex#L32-L42
[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L33-L40
[pin]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Statements.lean#L43-L54
