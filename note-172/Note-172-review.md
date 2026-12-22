# A proof can rule out short refutations even when the puzzle became solvable

**Note 172, Theorem 10.3** · [Anthropic’s crypto-notes, a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) · 22 December 2026

The paper describes a way to disguise a logic puzzle while preserving whether it has a solution. The formal theorem allows a replacement that changes the answer from **impossible** to **possible**. For a solvable puzzle, a sound proof system cannot prove impossibility in any number of steps. A promise that every such proof must be long then holds automatically.

The [authors disclose the missing direction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/README.md#L50). The additional finding here is the extent of the gap. **One extra switch can change an impossible case into a solvable one even under the paper’s size limit and with the local consistency condition satisfied.** Over the larger parameter range in Lean, there are cases where a single replacement can solve every target, even though the original misses almost every target.

This is a counterexample to inferring the paper’s equivalence from the checked conditions. The witnesses below are alternative circuits permitted by the formal statement. I did not find that the authors’ own circuit does this, disprove the paper’s existence claim, or refute its main lower bound.

## The four-row example

Think of a device with three slots. Each slot can hold one address or stay empty. There are four addresses, and the device answers yes exactly when the queried address is stored. Can it answer yes everywhere?

| Address | A possible three-slot setting | With “always yes” switched on |
|---|---|---|
| 00 | Yes | Yes |
| 01 | Yes | Yes |
| 10 | Yes | Yes |
| 11 | No | Yes |

Moving entries cannot fill all four rows. A new switch wired to the output makes the answer yes everywhere. Setting it to zero recovers the original device. **Being able to recover the original behavior does not rule out new behavior.**

The independent circuit test tried all 512 settings of the original and 1,024 of the modified circuit. The first can produce 15 of the 16 possible answer patterns. The second can produce all 16. These figures illustrate the wiring. The four-row example is too small for the theorem’s size condition. The next argument handles that condition explicitly.

## What the two statements ask for

A seeded circuit has ordinary input bits and adjustable bits called seeds. For a fixed target answer table `f`, the [formula τ_f(U)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/setup.tex#L32-L44) asks whether **one choice of the seeds** makes circuit U give those answers on all rows. The [Lean definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded/Circuits.lean#L41-L69) shares each seed across rows and forces the output value on each row to equal the target.

- [Theorem 10.3(a) in the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/lifting.tex#L40-L46) requires the original and replacement to be solvable for exactly the same targets.
- [The Lean theorem lifting](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Lifting.lean#L83-L89) requires a projection back to the original for each target. This guarantees that solutions to the original give solutions to the replacement. It leaves the reverse direction open.
- Part (b) gives a size bound on proofs of impossibility for certain formulas related to the replacement. The [definition of NeedsFregeSize](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Definitions.lean#L100-L103) quantifies over refutations. The [soundness theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege/Basic.lean#L164-L169) rules out every refutation of a solvable formula.

Under the [projection rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Basics/Projections.lean#L131-L155), every resulting condition must be automatic or follow from one old condition. A solution to the destination therefore gives a solution to the source of a projection. Projections also [compose](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Lifting.lean#L28-L30). These two facts are the basis of both constructions below.

## A switch that passes the checks within the paper’s size limit

**1. Build an impossible instance that passes the local checks.** Denote the constant in the lifting proof by C. Take depth `d = 1`, choose `h = n` sufficiently large, set `t = Cn²`, and use `m = 2t + 1` address slots. Each slot has an enable bit and n address bits. A slot matches if enabled and every bit agrees. OR the matches. The target is yes on every row.

This particular circuit U uses `u = (7n + 2)m` nodes. Each slot uses one enable seed, n address seeds, five gates per bit for equality, n ANDs to accumulate the enabled match and one OR into the running result. Since `m < 2^n` for large n, **no seed assignment achieves the target**. This is a direct circuit construction, independently of how the repository chooses its existential witnesses.

The [consistency premise](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Basics/Strategies.lean#L20-L29) allows an examiner to remember up to t answers and test a gate equation. Use a partial matching of occupied slots to distinct rows. Ensure every remembered row has a match and answer each query by ordinary circuit evaluation. A remembered wire depends on at most one slot’s contents and the pattern of matches for its row. This includes the OR gates, which depend only on that pattern. For a seed wire its value is independent of the input row.

Protect both the wire’s own slot and the slot matching its row. At most `2t` slots are protected. A new unmatched row can always be placed in a spare slot, overwriting an unprotected row when necessary. All remembered values stay the same. This also supplies a full assignment satisfying any one requested gate condition, by first covering its row. Forgetting answers discards obligations. This gives the required strategy, including the stronger single-condition check in Lean. It follows the [repository’s matching argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Lifting/LookupTable.lean#L53-L79). The proof of this strategy in the archive tracks distinct remembered answers by a covering list, so duplicate entries do not affect it.

**2. Leave room for two nodes.** At depth one the size budget is `(Cn)^10 u`. It grows polynomially in n and eventually fits below `2^n`. Thus both the paper and Lean admit these parameters. In the [proof of lifting](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Lifting.lean#L90-L108), C can be chosen as the stacking constant plus `21r + 28`, where r counts rule subformulas. Apply [stack_layers](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Lifting.lean#L53-L57) with zero extra levels and `B = (C−1)n`. This still exceeds the stacking threshold. The resulting W has size at most `B^10 u`. The rest of the proof uses its projection and flattening property, whose statement is independent of B, and the original C for consistency. Thus the same proof-size guarantee applies. For `n ≥ 2` there is room for at least two more nodes. The arithmetic is checked by `twoNodes`.

**3. Change the answer.** Add one new seed b and a final OR gate to W. The replacement V outputs `W(x) OR b`. For every target f, fix b to zero and assign the former output wire on row x to the constant `f(x)`. Keep the other W variables unchanged. The old equations become exactly the equations of W for f. The final gate now says `f(x) = f(x) OR 0`, which always holds. This is an allowed projection, because the old output is now an internal wire with a separate variable on each row.

Consequently `τ_f(V)` projects to `τ_f(W)`, and then to `τ_f(U)`. Every formula projecting to the first also projects to the second, so W’s entire proof-size guarantee transfers to V for every target. The formal conditions still hold. Yet setting b to one realizes the all-yes target. Any setting of W’s seeds supplies valid internal values by ordinary evaluation in gate order.

This gives an eligible U and V with opposite answers on the all-yes target. Every formula to which the transferred bound applies for that target is solvable. It follows that the bound holds for **any** requested proof length on those formulas.

## The larger Lean range permits every target to become solvable

The [authors also flag a size difference](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Masking.lean#L19-L21). The paper caps the allowed size expression at `2^n`. Lean caps it at `2^h`. The previous construction took the two equal. Here the gap matters.

Fix the positive lifting constant C. Take any `k ≥ 16` large enough that `C ≤ 2^k`, and set `n = 4k`, `h = 2^k`, `d = 1`. By the repository’s [lookup_table theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Lifting/LookupTable.lean#L124-L128), there exists a circuit U of size `1 ≤ u ≤ 84(Ch² + 1)(n + 1)` whose formula meets the consistency condition for **every** target. The independent proof `sizeBounds` establishes

```
u ≤ 2^(n−1)
(2n + 2) · 2^n ≤ (Ch)^10 · u ≤ 2^h.
```

U has at most u seeds. Each seed assignment determines just one table because the gates are acyclic. Among the `2^(2^n)` possible targets, U therefore realizes a fraction at most `2^(−2^(n−1))`.

Now use a replacement with one seed for each input address. For each row, AND its seed with the literals that recognize that address. OR the results. Counting the seed, at most n negations, n ANDs and one OR per row gives the leftmost size bound above. The circuit structure is fixed before the target is known. Programming its seeds with the answers to f realizes **every** f.

For each f, project all replacement variables to constants from that satisfying evaluation. Every projected equation is true, so this projection works with any original system. Every formula reducing to the replacement is also satisfiable. The entire proof-size condition is automatically true for every f, despite the original meeting the consistency premise for all of them.

This complete change of behavior occurs in the additional range allowed by Lean. The paper’s tighter cap excludes this full-table construction. The one-switch example above operates within both ranges.

## What remains intact

The [paper’s own construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/compiler.tex#L42-L52) argues for equivalence using how the wires are connected. An existence theorem can have several valid witnesses. Exhibiting one permitted by the weaker specification that violates the stronger condition leaves open the existence of a good one.

The [main lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Main.lean#L44-L60) uses a circuit that fits inside a stated size s with `s ≤ 2^n`. The proof uses the size and refutation properties. It does not require the masked circuit to have exactly the same range as its predecessor. The full-table example exceeds that budget. The all-yes function in the first example already has a tiny circuit, so it supplies no counterexample to the final lower bound either.

A precise way to close the specification gap is to add the implication “if the replacement realizes f, then U realizes f” for every target, and prove it for the intended construction. If the one-way result is all that is needed, label it as the part of Theorem 10.3 used for the main bound.

## What was checked

| Evidence | Scope |
|---|---|
| `LiftingCheck.lean` | Lean 4.34.1 checked the small gate counterexample, the two projection arguments, inheritance of the proof-size condition, the switch on named wires, the slot-count obstruction, the local strategy under explicit wire conditions, and the programmable table’s Boolean expression. |
| `SizeBounds.lean` | Lean checked the inequalities for all k and C in the stated range and the two-node allowance. |
| `slots_test.py` | Exhaustive four-row circuit checks, including 73 partial matchings and 29,952 single-wire extension cases. |
| `circuit_test.py` | The independent three-bit table realizes all 256 targets. Tests also cover a two-branch selector on 32,768 target, row and old-wire combinations. |
| Mathematical argument and source review | The numbering of named wires as the repository’s finite circuit, the concrete gate dependencies for the slot strategy, the counting argument, polynomial growth versus the exponential cap, and application of the original stacking and lookup results were checked by hand. |

The Lean harness uses source excerpts and a minimal standard-library environment. It treats the refutation bound as a predicate that can be instantiated with the original condition. It does not rebuild all of note 172 or machine-check the complete chain against Mathlib. The tests use independently constructed circuits. The evidence archive includes the extraction script, source locations and logs.
