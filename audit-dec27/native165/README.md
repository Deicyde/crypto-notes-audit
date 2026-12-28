# Note 165 · Which part of Theorem 1.3 does Theorem 1.1 need?

**The separation still follows even when unsuccessful tests run forever.** This is a check on the logical dependence of the two theorems. The actual [Theorem 1.3][paper] requires a verdict on every test. We rechecked [finding 16](../../main-theorems/Main-theorem-review.md#1-a-verifier-can-lose-its-time-bound-and-its-test-name) by going in both directions, adding the missing argument access and then removing even the promise of a rejecting verdict.

## Giving every verifier enough room

The [paper's model][fit] requires the extra arguments to fit. Neither [formal statement][statement] explicitly requires this. A particular verifier can satisfy the time and acceptance conditions but lose its deadline or be unable to address a certificate cell. Such a verifier is a valid counterexample to the guarantee about **that machine**.

We previously showed [how to transform any such witness](../repair165/README.md). That replay used extracted machine definitions and a certificate length specified by integer inequalities. There were two manual steps, matching the interfaces and identifying that length with the original real-valued ceiling. This replay checks both in Lean.

* [Native.lean](Native.lean) connects the iteration and function update notation to Mathlib. The [assembly script](assemble.py) loads the earlier 13 proof files together, using the actual RAM definitions and their original input and execution functions. It changes proof steps for iteration and register updates. It does not run the reduced definitions in the earlier extractor.
* [Contracts.lean](Contracts.lean) instantiates the schedule with the source's [logarithm][star] and [certificate length][length]. It proves that each original proposition is equivalent to one with positive constants and full initial access to the arguments. It then supplies the actual [library][lib] and [in-memory][mem] speedup theorems. Both equivalences retain the original range of **every integer** deadline from $n$ through $n^d$. The [in-memory convention][time] still tests the instruction at the deadline.

The new verifier may have different instructions, word width and time constant. A proof returning a verifier without the fit condition still cannot be used to infer that its original registers are wide enough.

## How little the downstream proof uses

Fix a source machine $U$ and a natural number $a$. At input length $n$, consider **only** the deadline $t=(a+1)n^2$. Ask for a verifier $V$ and natural numbers $C,K$ that may depend on $U,a$ and must work for every legal input. As in the formal statement there is no separate fit condition and the constants may be zero. Write $m=\lceil Ct/\log^*t\rceil$. The entire hypothesis in [Clock.lean](Clock.lean) is the equivalence

> $U$ accepts within $t$ steps if and only if some certificate of $m$ words makes $V$ accept every test within $Km$ steps.

The right-hand side uses the actual library machine operations. A test succeeds if the machine halts with output exactly `[1]` within the budget. A test need never print `[0]`. That equivalence suffices at this deadline in the [source proof][use]. The [final application][diagonal] takes $U$ from the time hierarchy theorem and $a=2K_0$ for its time constant $K_0$. We do not claim the premise is minimal. The [test for failure][fail] simulates a bounded number of steps and asks whether acceptance occurred. It can check a failure without waiting for the verifier to reject.

[consequence.py](consequence.py) takes the proof up to Theorem 1.1 from the pinned commit, substitutes this hypothesis for the use of the speedup theorem, and passes the hypothesis through the remaining argument. It imports the **statement** of Theorem 1.3, padding machinery and the time hierarchy theorem. The generator follows the imports through 47 local modules, including 20 from the note. Neither the proof of Theorem 1.3 nor the proof of Theorem 1.1 is imported into this compilation. It derives the exact proposition [`Separation`][sep]. Separately, it derives the one-deadline hypothesis from `Speedup`, since a sufficiently large fixed exponent accommodates the chosen deadline at every allowed length.

The [paper's proof][round] rounds the deadline up to a power of two and only needs sufficiently large lengths. Its Step 2 asks whether the verifier **rejects**. That works because the printed speedup theorem guarantees a timely verdict. Allowing nonhalting tests would require changing that step to check **failure to accept by the cutoff**, as Lean does. The preceding one-deadline proof uses the formal theorem for unrounded deadlines.

## Do the extra deadlines change the result?

The [printed theorem][paper] only promises powers of two. At length three and $a=0$ the preceding test would ask for nine steps. We checked the proof again **without asking for any such time**.

[Power.lean](Power.lean) fixes the exponent at three. For each source machine, one verifier and one pair of constants must work on every legal input and every power of two between $n$ and $n^3$. We keep just the acceptance equivalence in the library model. In this weaker premise the cutoff $Km$ is part of the acceptance test. A machine that misses it may accept later. Increasing the cutoff arbitrarily could change the answer.

Here is how [round.py](round.py) modifies the hierarchy argument. Choose the largest power of two at most

$$\min\{2(a+1)n^2,\ n^3\}.$$

* At every allowed length $n\ge2$ this is a legal deadline. It is at least $n$ and at most $2(a+1)n^2$. The RAM can compute it within the proof’s allowance.
* Once $n\ge 2(a+1)$ it is **strictly greater** than $(a+1)n^2$. In particular, an exact power of two is doubled. The paper chooses the least power *at least* its quadratic time. Either choice covers the required run for large inputs.
* The subquadratic simulation decides acceptance by this rounded deadline at every allowed length. Its use as a computation of the hierarchy language needs correctness only on sufficiently long inputs. With $a=2K_0$ the proof uses $n\ge2(2K_0+1)$ in addition to the hierarchy and time thresholds.

This second implication proves that the separation does not depend on the extra non-power deadlines in the formal statement. It uses the library machine conventions. It does not identify the paper's in-memory executions with library executions on individual inputs.

## A concrete difference on every negative input

Could the equivalence alone secretly force the same verifier to halt on every test? [Silence.lean](Silence.lean) transforms any library program. Each old instruction becomes a pair. Before printing a zero, the new program enters a loop at the first instruction of the pair. Other pairs perform the old instruction with the jump destinations doubled.

* If the old program halts with output `[1]` by step $k$, the new one halts with that output by $2k$.
* If the old program halts with output `[0]` by step $k$, the new program has its instruction pointer inside the program at **every** step. It never halts.

[Alternative.lean](Alternative.lean) applies this transformation to the verifier supplied by `Speedup`. Keep its multiplier, test names and certificate length, and double its test budget. At the selected quadratic deadline, for every legal certificate and test name, affirmative tests stay affirmative. All other legal tests now run forever. For every input where the source does not accept in time, **each** legal certificate has a test that never halts. This includes rejection and failure of the source to halt by its deadline.

For instance, take an always-rejecting source, $a=0$ and $n=2$. The selected deadline is four, a power of two allowed at exponent two. Even here every certificate has a divergent test.

These new verifiers still suffice for the formal argument for Theorem 1.1. They need not witness the original Theorem 1.3. This also explains why the earlier [width lower bound](../clock165/README.md) explicitly uses timely verdicts. A condition can be essential to that comparison without entering the downstream separation argument.

## Which conclusions survive?

The difference between deciding **all** inputs and deciding all **sufficiently long** inputs matters here. The intermediate conclusion is one language in nondeterministic linear time that no deterministic machine can decide within the stated little-o bound even after discarding all short inputs. [The source][eventual] calls the opposite property `EventuallyEasy`. The one-deadline and power-of-two arguments each give this stronger intermediate conclusion.

[outcomes.py](outcomes.py) then rebuilds the [explicit worst-case statement and the title][worst], [Corollary 1.2][grand] and [the automata application][dfa]. The same 67 local source modules, including 40 from Note 165, suffice for the two downstream arguments and these applications together. The original modules proving the speedup, the separation, the corollary and the final automata reduction are absent from this compilation. We reuse background results, including the simulation lemmas and the nondeterministic upper bound for automata.

### Can all the difficult inputs be malformed?

[Finding 19](../../note-165/README.md#finding-19--restrict-the-lower-bound-to-valid-automata) concerns the treatment of nonexistent accepting states. The formal [natural problem][natural] is defined on a language of raw word sequences. Its worst-case hardness on that domain by itself would not settle the question about valid automata.

Using [the earlier strict writer](../../note-165/Promise.lean#L58-L114), [strict.py](strict.py) and [PromiseUse.lean](PromiseUse.lean) establish the following statement in the library model, under either weaker verifier hypothesis.

> For every deterministic machine there is a positive $\varepsilon$ and there are arbitrarily long inputs of length $n$ encoding proper partial automata with distinct transition keys, on which the machine cannot finish with the correct answer in fewer than $\varepsilon n\sqrt{\log^* n}$ steps.

If the machine always finishes correctly on sufficiently long inputs of this form, it really does take that long infinitely often. For an arbitrary machine, an incorrect answer or a failure to halt also satisfies the conclusion. The inputs and the constant may depend on the machine. We do not guarantee both yes and no instances or every sufficiently large length.

The inputs are specifically the deduplicated encodings of [systems of equations][equations]. For $S$ equations and $C$ named constants, with $1\le C\le S$, there are $2S+1$ states, $2S+2$ letters and just one accepting state, numbered zero. The initial state is $C$ and the target size is $C+1$. Each code has [exactly](../../note-165/Promise.lean#L168-L206) $6+9S+6C$ words including the target. These lengths are all multiples of three.

The proof checks a lower bound on the **output length** as well as the usual upper bound. The reduction uses at least as many constants as input words. Consequently a machine guaranteed to be correct only above some length cutoff can be used on outputs from correspondingly long inputs. We verify the writer on this restricted input set and run the solver only there. No assumption about its behaviour on other inputs is needed. The final step adapts the [original worst-case argument][worst] to this restricted set.

### Does the result hold for the machine used in the paper?

Yes. The [printed model][model] starts with the input in memory. The library instead supplies a separate input array. The [original simulation theorem][simulation] takes a machine that decides a language on **every** input. That assumption would exclude a solver that is correct only on the strict inputs above.

[memory.py](memory.py) reuses the source interpreter and [Interpreter.lean](Interpreter.lean) checks the stronger form needed here. One library machine and one constant $K$ work for all inputs and all times at which the in-memory machine has reached a verdict. It returns the same verdict in at most $K(t+\lfloor\log_2 n\rfloor+1)$ steps. It receives the input alone. The proof uses the pairs $(x,t)$ satisfying the halting condition to index the guarantee. Execution does not require an additional clock, a promise checker or a certificate of halting.

This gives the same individual-machine worst-case statement in the in-memory convention. As in [the definition][after], reaching the accepting or rejecting instruction by step $t$ suffices. The simulation uses the empty guess stream. It covers all deterministic machines and makes no assertion about other guess streams. On an input on which the original machine never halts, the simulator has no obligation. The [printed corollary][cor] and both numbered theorems survive the comparison.

## Replay

Use a clean checkout of the pinned source at `a9d52cd52f439085d5bcb306a8c318cd258878e9`, Lean 4.34.1 and Python 3.10 or later. From absolute paths run

~~~sh
SOURCE=/path/to/crypto-notes
AUDIT=/path/to/crypto-notes-audit
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build RamLinearTime.Automata RamLinearTime.InMemory.Speedup
lake env sh "$AUDIT/audit-dec27/native165/replay.sh" "$SOURCE"
~~~

We first checked eight modules separately. The [runner](replay.sh) rechecks the same proof bodies in a temporary directory with the last five grouped into one file, each in its own section. Their external imports move to the top of that file. The proof of the full speedup, the conditional separation proof and the transformation of a program that prints zero remain in separate modules. The runner rejects proof placeholders and treats warnings as errors. Its [100 dependency reports](expected.log) match the [fresh replay](verified.log). Several Lean files here are fragments. The runner assembles them into complete modules from the pinned sources and the earlier audit files, including a digest check on the strict writer. For strict linting, the generators remove a redundant simplification rule in the source interpreter and another in the earlier proof. They also simplify one tactic sequence in that earlier proof. The transformation of the downstream proof reuses the source argument and background lemmas. The purpose is to isolate the dependence on the speedup specification.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/intro.tex#L27-L34
[fit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/model.tex#L23-L25
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L33-L64
[star]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Background/LogStar.lean#L44-L51
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Background/Growth.lean#L24-L32
[lib]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Speedup.lean#L88-L108
[mem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/InMemory/Speedup.lean#L187-L199
[time]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions/InMemory.lean#L83-L97
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean#L85-L115
[fail]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean#L37-L69
[sep]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L14-L16
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/separation.tex#L36-L44
[diagonal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean#L133-L138
[eventual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation/Padding.lean#L19-L21
[worst]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean#L166-L195
[grand]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Grandjean.lean#L21-L39
[dfa]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata.lean#L111-L149
[natural]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L18-L31
[equations]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Equations.lean#L16-L43
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/grandjean.tex#L31-L34
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/model.tex#L8-L19
[simulation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/InMemory/OnLibrary.lean#L187-L215
[after]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions/InMemory.lean#L94-L103
