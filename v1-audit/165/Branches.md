# Note 165 · Could a computation evade the worst-case running-time bound?

**No.** In the [word RAM of Definition 4.1][model], each guess can depend on the whole history. The time bound applies even to a branch that would run forever. [Lean][accept] quantifies over finite lists, and an exhausted list [silently supplies zeros][step]. If those lists missed even one possible prefix of a computation, the upper bound in [Theorem 1.1][main] could apply to a weaker notion of nondeterminism.

## Exact test

[Branches.lean](Branches.lean) defines reachability by choosing a fresh word of the actual machine width on **each transition**. The program can ignore that choice. No future answers are stored between steps. We checked both directions at each finite time $t$.

* Every list execution is a branch. At each step use the low $w$ bits of the next answer, or zero after exhaustion. Only a guess can use those bits.
* Every reachable state at time $t$ is attained by some list. The induction proves more. Given any prescribed unused suffix, one can arrange for exactly that suffix to remain at the end. On a guess step prepend the chosen word to the desired suffix for the preceding state. On every other instruction leave the suffix alone.

This argument includes branches with arbitrarily many future guesses. An infinite computation still running after the deadline would give a reachable nonterminal state at that deadline and hence a finite list contradicting the formal bound. Conversely a list reaching acceptance gives a legal computation. Reading the program counter and testing for acceptance or rejection [uses no future guesses][run].

## Consequence for the actual theorem

The last declaration takes the [upstream separation][sep], transfers its witness by [the simulation into the in-memory model][upper], applies the branch equivalence above and rules out a fast deterministic in-memory decider by [the reverse simulation][lower]. The same language appears on both sides. The simulation changes the constant in the linear budget. The transfer preserves linear time and the exclusion of $o(n\sqrt{\log^* n})$ deterministic time. If the final halt instruction itself costs a step, add one to the upper budget. Any decider meeting a charged deadline also meets that deadline when the halt instruction is free, so the lower bound still applies.

The [Lean log](Branches.log) records the dependencies of the four checks. We ran Lean 4.34.1 with prebuilt modules for the pinned note, its shared library and Mathlib on LEAN_PATH. The audit proof imports the separation and two simulations. It does not independently reprove their internal algorithms or the time hierarchy theorem. This check concerns Theorem 1.1. [Finding 16](Width.md) concerns the separate verifier interface.

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Branches.lean | diff -u Branches.log -
~~~

[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/model.tex#L5-L21
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/intro.tex#L9-L15
[accept]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions/InMemory.lean#L90-L114
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions/InMemory.lean#L51-L73
[run]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions/InMemory.lean#L75-L81
[sep]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean#L134-L164
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/InMemory/OfLibrary.lean#L529-L543
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/InMemory/OnLibrary.lean#L222-L228
