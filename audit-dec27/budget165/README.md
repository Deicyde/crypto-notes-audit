# Note 165 · A timeout and a rejection have different costs

**The obligation to give a verdict on every test doubles the minimum word width for one fixed source.** The [formal Theorem 1.3][speedup] requires a verifier to answer yes or no by its deadline. The [argument for Theorem 1.1][downstream] only asks whether it said yes by then. We tested the difference while keeping the same source, the same deadline range and even the same certificate and time constants for the two upper bounds.

This is a check on the strength of a hypothesis. The [paper][paper] and Lean both include the obligation to halt. There is no missing verdict condition in Theorem 1.3. This comparison explains why that condition mattered in the [earlier argument about width](../clock165/README.md) even though the formal separation can use less.

## Exactly what changes

Use the [library model][word] with $n\leq t\leq n^2$. The [source](Slow.lean) ignores its input, sets a register to one 255 times, then prints one. It first accepts at step 256, whatever the input. A word holds $c(\lfloor\log_2 n\rfloor+1)$ bits. Lean calls $c$ the factor plus one, so one is the minimum possible multiplier.

| Requirement on the verifier | Least $c$ for this source |
|---|---|
| Some certificate passes every test in time exactly when the source accepts in time. Every test on every legal certificate must also produce a verdict in time. | 2 |
| Keep the same acceptance equivalence. A test that fails to accept by the deadline may time out. | 1 |

[Compare.lean](Compare.lean) checks the full statement against the original `Speedup` by definition. It then removes exactly the first conjunct of the verifier conditions. Its theorem `sharp` proves the table. The [source language of instructions][instructions], the choice of input, and all universal and existential quantifiers over certificates and tests remain unchanged. We make no additional demand that the arguments fit. That is the separate issue in [finding 16](../../main-theorems/Main-theorem-review.md#1-a-verifier-can-lose-its-time-bound-and-its-test-name).

## Why one copy of the length bits cannot always suffice

Take 16 zero words. The source has yet to accept at 128 steps and has accepted by 256. Both deadlines are allowed powers of two. At $c=1$ the verifier has five bits per word. Both deadlines read back as zero. The two certificate lengths are $32C$ and $64C$ for any certificate constant $C$.

Take the passing certificate at 256 and truncate it to $32C$ words. If $C>0$ the prefix already covers everything the verifier can read of the certificate. If $C=0$ both certificates are empty. The array lengths differ by a multiple of 32, so the length instruction also gives the same answer. With the same test name, the two executions are identical at every step.

The shorter run must already have given a verdict by its cutoff. A rejection cannot turn into an acceptance. So every test would also accept in time at 128, contrary to the source answer. The [two-deadline lemma](../clock165/Clock165.lean#L94-L122) rules out **all** multiplier-one verifiers, with no restriction on their program, $C$ or time constant $K$.

## Two matching programs

For both programs set $C=4$ and $K=1$. Write $m=\lceil4t/\log^*t\rceil$ for the [certificate length][growth]. Each test gets $m$ steps.

* **Full guarantee.** A [five-instruction checker](Fast.lean) with multiplier two reads $t$ and prints the result of $255<t$. The deadline fits because $t\le n^2$. When the register is too short for 255, that constant becomes the largest word, and the test still gives the right answer. Every test has at least five steps since $\log^*t<t$ for $t\ge2$.
* **Acceptance alone.** Run the source program itself as the checker. It never looks at the deadline, certificate or test name. For every $t\ge2$, $m\ge256$ holds exactly when $t\ge256$. The smallest width multiplier suffices. For example, at 128 steps the test has given no verdict at its cutoff. It will print one at step 256. The program always eventually halts. This upper bound even works for every polynomial exponent.

The equivalence about $m$ needs a check because the budget drops at jumps of $\log^*$. For $2\le t\le16$, $m\le64$. From 17 through 65,536, $m=t$. Above that range, put $h=\log^*t$. If $h\le255$ then $255h<4t$ immediately. Otherwise $255h<h^2\le4t$ by the [source growth estimate][growth]. The theorem `budget` covers all lengths.

The [paper's Step 2][step] looks for a rejecting test. A timeout would require a change to that step. The Lean proof already [tests the absence of acceptance by the cutoff][failure]. This comparison is specific to the library model and this source. It gives no change to the time separation.

This is an exact cost for a verifier required to work at **all** legal lengths. At lengths at least 256 this source accepts by every permitted deadline. If correctness were needed only for sufficiently long inputs and we imposed no fit condition, an always-accepting verifier of multiplier one would suffice.

## Replay

Use Lean 4.34.1, Python 3.10 or later and absolute paths to the pinned source at `a9d52cd52f439085d5bcb306a8c318cd258878e9` and this checkout.

~~~sh
SOURCE=/path/to/crypto-notes
AUDIT=/path/to/crypto-notes-audit
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build RamLinearTime.Statements RamLinearTime.Background.Growth RamLinearTime.Background.Polynomial Shared.Complexity.WordRAM.Basic
lake env sh "$AUDIT/audit-dec27/budget165/replay.sh" "$SOURCE"
~~~

The [assembly script](assemble.py) checks the digest of the earlier clock file, extracts its library argument and two legal deadlines, and adds the three proof fragments here. The [runner](replay.sh) rejects proof placeholders and checks [ten axiom reports](expected.log), including the earlier lower-bound lemma, against a [clean replay](verified.log). The [independent calculation](finite.py) checks 87,423 length and deadline pairs, each deadline through 100,000 starting at two and both sides of the next tower jump. The [log](finite.log) also records the array comparisons for 65 certificate constants.

[speedup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L33-L44
[downstream]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean#L86-L115
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/intro.tex#L27-L34
[word]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordMachine.lean#L29-L39
[instructions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L16-L94
[growth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Background/Growth.lean#L9-L40
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/separation.tex#L42-L46
[failure]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean#L27-L49
