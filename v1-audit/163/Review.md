# Note 163 · Does the zero-space repair lose part of the stated exponent range?

**Finding 103 survives, and so does the full positive range in Appendix B.2.** The paper gives a bound for every sufficiently small exponent. The formal theorem asks for the existence of one. We checked the difference because repairing a zero in the cost formula could in principle preserve an existence claim while losing the advertised range.

## What fails

The [appendix][paper] multiplies time by $s^k p(n)$ on each input, where $k\ge1$ and $p$ is polylogarithmic. Under the [actual RAM measure][model], a program can read the first bit and answer in two steps. On a leading zero every register stays zero. On a leading one it returns the other answer. Both behaviors occur at arbitrarily large lengths.

With the literal product the simulator must use zero steps on the leading zero. [Instruction zero][sem] must then already halt, fixing the answer on both inputs. The problem is the zero cost on **one** input of a nonconstant program. The [earlier criterion][unit] gives the exact restriction on programs and counterexamples for the three named models with Lean's space conventions. We reproduced its 28 dependency reports with Lean 4.34.1. This refutes the unqualified examples under those conventions. The conditional transfer itself remains valid.

## What the formal theorem supplies

The [formal predicate][formal] replaces $T,s$ with $T+1,s+1$. The [statement][statement] asks for some positive space exponent. For a gap $d>0$ the [proof][choice] takes $e=d/(k+1)$, spending $ke$ on space and a further $e$ on the polylogarithmic factor. This works, but it is only one point in the interval. For example, if $k=1$, the proof chooses $d/2$ while the paper also permits $3d/4$.

## Using every exponent in the paper

Suppose the target RAM lower bound holds at time exponent $C$ and space exponent $E$. Set $d=\min(E,C-c)$. Fix the simulation exponent $k\ge1$. For **any** $e$ with $ke<d$, the available slack $d-ke$ is positive. By the [polylogarithmic estimate][poly], for every sufficiently large $n$ the simulator's own factor $p(n)$ is at most $n^{d-ke}$. A source solver using $T\le n^c$ and $s\le n^e$ would then give a RAM solver with

$$
s^k p(n)\le n^d\le n^E,\qquad T s^k p(n)\le n^{c+d}\le n^C.
$$

The same inequalities apply with minimum charges $\max(1,T),\max(1,s)$ when $c,e\ge0$. Passing from the two added ones to these minimum charges multiplies the polylogarithm by at most $2^{k+1}$, absorbed without spending any fixed fraction of $d$. The [existing normalization proof][norm] keeps every positive $k$. A formal exponent zero can be increased to one.

This proves the transfer for **each** $0<e<\min(E,C-c)/k$ at nonnegative time exponent $c$. The literal product proof needs no sign restriction on either source exponent. The strict inequality matters. At equality there is no margin for an unbounded polylogarithm. We make no equality claim.

The [main RAM theorem][main] is established before this model transfer. Its generic extension uses the added units. The Turing and word machine results have their own simulations. No lower bound is refuted by the zero-cost examples.

## Reproduction and limits

Use the pinned Mathlib dependencies on the Lean 4.34.1 search path and run **sh rate.sh /path/to/crypto-notes** here. The [script](rate.sh) extracts the pinned RAM, solution predicates and growth lemmas directly from Git. Compare [the dependency report](Rate.log). The [new proof](Rate.lean) checks both cost conventions for an arbitrary promise problem, conditional on the specified simulation for a fixed exponent. Taking the contrapositive transfers the lower bound. The connection of the minimum charge to the added units uses the earlier normalization, checked separately. The proof does not assert that any particular machine meets the literal simulation requirement.

For the earlier criterion run **sh audit-dec27/unit163/replay.sh /path/to/crypto-notes** from the audit root in the same environment. The [runner][runner] compares the reports internally. These are targeted checks, with no full upstream build.

[unit]: ../../audit-dec27/unit163/README.md
[norm]: ../../audit-dec27/unit163/Unit.lean
[runner]: ../../audit-dec27/unit163/replay.sh
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/appendices.tex#L31-L33
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/model.tex#L11-L21
[sem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/RAM.lean#L83-L111
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/OtherModels.lean#L130-L136
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Statements.lean#L12-L37
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Models/SimulatedByRAM.lean#L11-L34
[poly]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Models/Bounds.lean#L12-L29
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Main.lean#L49-L84
