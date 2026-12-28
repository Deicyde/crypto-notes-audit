# Note 165 · Every verifier can be given enough room

**Finding 16 concerns the particular verifier a caller receives. It does not weaken the existence claim in Theorem 1.3.** In either RAM model, take *any* verifier satisfying the stated conditions. A fixed transformation gives another verifier that receives every argument intact and still meets the speedup bound. The transformation never consults the speedup proof, the source program or the predicate being verified.

The [original example](../../main-theorems/Main-theorem-review.md#1-a-verifier-can-lose-its-time-bound-and-its-test-name) and [minimum-width differences](../../note-165/fits/README.md) stand. The [previous repair](../../note-165/fits/README.md#the-two-repairs) showed that the authors' own construction supplies enough room. This result applies to every witness. It permits a different program, a larger fixed word multiplier and a larger time constant. Simply running the old instructions with wider arithmetic can change the answers.

A [direct recheck on the original machine modules](../native165/README.md) verifies the two interface identifications and the certificate schedule in Lean. It also checks exactly which part of the verifier guarantee the proof of Theorem 1.1 uses.

## The comparison

The [paper's model][paper-model] requires the extra arguments to fit. Its [Theorem 1.3][paper-speedup] requires a positive certificate constant and considers powers of two. Both [Lean statements][statements] permit zero constants, omit the separate fit guarantee and cover **every integer** $n\le t\le n^d$. Keep that larger set of deadlines in both directions of the comparison.

Let $c$ be the old verifier's word multiplier, $C$ its certificate constant and $K$ its time constant. For $C>0$ set

$$
c'=c+d+C+4,\qquad C'=C,\qquad K'=2K+21.
$$

The new program depends only on $c$ and the old instructions. The multiplier also uses $d$ and $C$. All choices precede the input, certificate, test and deadline. For each fixed exponent and each predicate $A(x,t)$, the [two equivalences](Witness.lean#L99-L115) hold separately in the library and in-memory models.

* A verifier meeting the original verdict and budget requirements exists **if and only if** one meeting them with positive constants and full initial argument access exists.
* The forward implication [compiles the given witness](Witness.lean#L46-L97). In the converse direction, keep the same witness and forget the extra guarantees.
* To specialize to Theorem 1.3, take $A(x,t)$ to mean that the source accepts by $t$ in the respective [library][library-definition] or [in-memory][memory-definition] convention. The source, its width and its deadline are unchanged. This comparison does not identify the two conventions or deduce all integer deadlines from powers of two.

## Why the time bound survives

Write $\lambda=\lfloor\log_2 n\rfloor+1$, $w=c\lambda$, $W=c'\lambda$ and $m=\lceil Ct/\log^*t\rceil$. The [library scale][scale] is a maximum over the original length and entries. By [input admissibility][input] every entry is less than $n$, so the [checked scale](Readback.lean#L8-L20) equals $n$. The augmented array does not set the width.

[Costs.lean](Costs.lean) gives $m\le Ct$ and $\lambda\le4m$. The [room bound](Interface.lean#L70-L91) gives $w<W$ and $n+t+m+3<2^W$. Thus $t$ and the full library length fit, and the in-memory layout has room for the input and certificate. [Readback.lean](Readback.lean) checks the initial registers, the library length instruction and an address reading back each supplied cell, including arbitrary high bits of certificate words and test names.

**Copying the input could exceed the budget.** When $t=n$, $m$ can be smaller than $n$ by an unbounded factor. The [in-memory compiler](InPlace.lean) leaves all memory in place. At each original address the low $w$ bits of the wide cell equal the simulated cell. A load masks its result. A store uses the narrow address and narrow value already held in registers. This preserves the relation even if the program overwrites its own inputs or certificate. In the [library compiler](Separate.lean) the separate input and length instructions are masked too. This reproduces even a wrapped array length. The working memory starts at zero.

The setup counts how often $n$ can be shifted right before becoming zero. Each iteration adds $c$ to a counter. The result $w$ fits since $w<W<2^W$. Shifting one left by $w$ and subtracting one gives the [mask](Interface.lean#L99-L111). The [memory setup](MemoryPrefix.lean#L7-L13) copies $n$ and masks the incoming $t,u$ for the simulation. The [library setup](LibraryPrefix.lean#L6-L12) reads $n$ from the first array cell. The exact costs are $3\lambda+7$ and $4\lambda+5$ respectively.

Each old instruction has two code positions. Old register $r$ uses register $r+6$. Register zero holds the mask, and register one holds an intermediate result. With a setup of $b$ instructions, the old program counter $i$ maps to $b+2i$. The branch is the second instruction of its pair, so falling through and jumping both reach the right position. Out-of-range targets still run past the end. The [word proofs](Words.lean#L11-L92) check all operations, including division by zero, large shifts, wrapped subtraction, equality and order. The [layout proof](Words.lean#L99-L134) checks both positions after the setup. Deterministic calls have empty guess streams. A draw there gives zero, and the generated in-memory program contains no guess instructions.

The [in-memory execution theorem](MemoryResult.lean#L55-L76) and [library execution theorem](LibraryResult.lean#L31-L39) allow extra time after a verdict. The compiled in-memory machine stays at its terminal instruction. A halted library program retains its output. Both setup costs plus $2Km$ are at most $(2K+21)m$.

## Why both quantifiers survive

Project each wide certificate word and each wide test name modulo $2^w$. [The projection](Interface.lean#L5-L36) preserves length and is onto in both arguments. The high bits are initially available to the verifier, which may choose to ignore them. The fit requirement concerns what is supplied. It does not require every bit to affect the verdict.

* From a passing narrow certificate, use the same words in the wide machine. Every wide name projects to a legal old name, so every test still passes.
* From a passing wide certificate, project it **once**, before considering the name. Test each narrow name by its identical wide representative. The old verifier must give a verdict. If it rejected, the simulation would reject. In memory the terminal instruction cannot be both accept and reject. In the library the one deterministic run with the empty stream cannot have both output lists `[0]` and `[1]` at the common budget. Thus the projected certificate passes every old test.

[Repair.lean](Repair.lean#L13-L31) proves the quantifier argument using totality on every certificate and test. [The two applications](Repair.lean#L48-L91) establish uniqueness in the respective semantics. No assumption that the certificate was honest is needed.

## Boundary cases

The proof includes $n=2$, where $\lambda=2$. At $t=2$ the certificate has $2C$ words. If $d=0$, the interval $n\le t\le1$ is empty. No argument needs a nonempty deadline interval to establish a uniform witness.

For $C=0$ use $C'=1$ and $c'=c+d+C'+4$. In memory the old budget $Km$ is zero. The initial fetched instruction alone gives the verdict, independent of all data. Replace the certificate length and use intermediate time constant zero, then compile with $K'=21$. In the library no zero-step run can print even one word. A zero certificate constant is therefore impossible at any eligible deadline. The [zero cases](Repair.lean#L93-L121) and [whole-witness proofs](Witness.lean#L54-L97) also cover zero $K$.

The [separation proof][separation] already uses the timed acceptance equivalence. The new transformation shows that full access is recoverable from the original verifier requirements alone. It does not repair a fixed-width witness while preserving that width.

## Replay and proof boundary

Run `sh replay.sh /path/to/crypto-notes` at upstream revision `a9d52cd52f439085d5bcb306a8c318cd258878e9`. The [runner](replay.sh) checks the pin, rebuilds in a temporary directory using Lean 4.34.1 and compares [50 axiom reports](expected.log). It rejects proof placeholders and warnings. No Mathlib build is needed.

The runner imports the unmodified shared [WordRAM program semantics][word-op]. It regenerates [the machine and scale](WordSource.lean) and [the in-memory extract](MemorySource.lean) from the pinned files and compares the results byte for byte. The [extractor](extract.sh) replaces the Mathlib prelude with Std, natural-number notation, pointwise function update and ordinary finite iteration. The latter applies the same step $k$ times. The full project is not imported.

[Witness.lean](Witness.lean#L9-L45) expresses the two statements using an arbitrary source predicate and an integer schedule. Take the note's [iterated logarithm and ceiling][ceil]. For $t\ge2$, [the source bounds][log] give $0<\log^*t\le\lfloor\log_2 t\rfloor+1$. The ceiling is at most an integer $b$ exactly when $Ct\le b\log^*t$, by positivity of the divisor. This identification with the Mathlib definitions and the comparison of the restated interfaces to [Statements.lean][statements] are by inspection. The compilation, both runs, cost arithmetic from those schedule properties, readback and both implications for whole witnesses are proved in the replay. It does not rerun the upstream speedup or separation proofs.

[paper-model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/model.tex#L5-L25
[paper-speedup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/intro.tex#L27-L34
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L33-L64
[input]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions.lean#L25-L43
[library-definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordMachine.lean#L25-L39
[memory-definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions/InMemory.lean#L64-L97
[scale]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordMachine.lean#L25-L36
[separation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean#L86-L115
[word-op]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L28-L99
[ceil]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Background/Growth.lean#L24-L35
[log]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Background/LogStar.lean#L44-L51
