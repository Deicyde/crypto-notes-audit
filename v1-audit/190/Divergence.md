# Note 190 · What happens when the simulated computation never returns?

**The omitted part of [Lemma 5.4][paper] holds for the actual simulator.** We proved in Lean that every point reachable on such an input has a next step. In particular the simulator can neither stall at a free internal port nor accidentally reach the exit. The result supplies the missing behavior in the paper's original backward orbit. The [formal main theorems][main] also have an independent route through the [one-sided construction](README.md).

## What the existing guarantee misses

The [published Lean lemma][partial] specifies the answer only on inputs where the partial function is defined. The [authors flag the omission][readme]. It matters when running the network backward at the first term of the enumeration, whose predecessor is undefined.

Here is a nonempty example. Let $f(x)=0$ for $x>0$ and let $f(0)$ be undefined. For any distinct primes $p,q$, the [one-line identity gadget][skip] takes $p^x$ to $p^x q^{f(x)}$ on **every** defined input. On the remaining input $p^0=1$ it reaches its exit immediately. The existing guarantee alone cannot justify an infinite path there. The theorem **one_sided** in [Divergence.lean](Divergence.lean) verifies this example.

## Checking the actual construction

For a partial computable function, the proof of [exists_eval_partrec][partial] obtains a while program $P$ with the following [two-way guarantee][exact]. Starting with $x$ in register zero, a final register state is possible exactly if the function returns some $y$ and the state consists of $y$ in register one and zeros elsewhere. Quantifying over **every** final state rules out termination with a malformed answer.

Our theorem **fullEval** accepts that exact interface. It constructs the [same gadget][bennett] for both cases. On a defined input it simulates $P$, copies the answer and erases the history by reversing the simulation. On an undefined input it stays inside the first simulation forever. Here are the critical steps.

1. **Layout.noRun** follows the [four program constructors][program] and their [network implementations][sim]. For a sequence, either the first part never finishes or its [verified finite run][finite] puts the second part into a state from which it cannot finish. For a loop, a zero test that would exit is impossible. If the body finishes, the next round must still diverge. Crossing the feedback wire consumes one step of the requested finite path length. If the body itself diverges, induction on the strictly smaller body supplies all lengths.
2. **Network.forever_of_room** converts these finite paths into a statement about the actual [partial injection][theta]. The entry port and value determine a unique initial point. Determinism forces all longer paths to share every shorter initial segment. Consequently *every reachable point* has a successor. The proof counts real wires, so a putative loop consisting only of empty computations cannot establish this.
3. **forever_not_takes** checks that such a path cannot use the gadget's exit. The [exit port has no outgoing wire][free]. Wiring other gadgets to it later cannot change a path which never gets there.

## Effect on the paper's network

Take the [injective enumeration][cycle] starting at zero. Its successor and predecessor functions are partial computable by searching the enumeration. Use the stronger evaluator for each. Forward trips are unchanged. In reverse from $(L,1)$, undoing the move leaves the value $1=3^0$. The predecessor evaluator now runs forward on zero. There is no predecessor of zero, so the walk stays inside that evaluator forever. This proves the missing backward step for the paper's $(1,1)$ line without inserting an extra line. The [published Lean network][guard] instead starts with a free odd input and needs no negative iterates. Neither Theorem 5.1 nor Theorem 1.1 loses a hypothesis.

## Replay and limits

Set **SOURCE_ROOT** to the pinned upstream checkout and **LEAN_PATH** to its built Mathlib and dependency paths. Run **bash replay.sh** and compare [the output](Divergence.log). The [script](replay.sh) takes the program definitions through the register initialization and the three network modules from Git. It combines them into one temporary module with narrower Mathlib imports. Lean 4.34.1 checks the new proof against these declarations. The connection to the existing program existence theorem and the final assembly of the two-sided network were checked by hand. We did not rebuild the full project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/tex/one-relator.tex#L81-L94
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Main.lean#L23-L33
[partial]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Orbit.lean#L27-L38
[readme]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/README.md#L42-L45
[skip]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Gadgets.lean#L40-L55
[exact]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/Minsky.lean#L106-L121
[bennett]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Bennett.lean#L145-L154
[program]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/WhilePrograms.lean#L9-L25
[sim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Bennett.lean#L33-L53
[finite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Bennett.lean#L92-L130
[theta]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Networks.lean#L42-L82
[free]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Networks.lean#L95-L109
[cycle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/tex/one-relator.tex#L96-L102
[guard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Orbit.lean#L130-L137
