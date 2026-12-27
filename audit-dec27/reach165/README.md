# Note 165 · A single transition changes the optimum from one state to all states

**The verifier can always restrict its colors to states reached by the listed transitions alone.** Requiring colors on every state can give the largest possible overestimate, even on a complete, deterministic table with one accepting state. We checked the [natural problem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L28-L31) used for the [paper's example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/intro.tex#L15-L20). The verifier keeps the necessary distinction. Neither the upper bound nor the lower bound fails this check.

## Exactly which states matter?

For an [input table](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions.lean#L164-L183), call the start forced. Whenever a listed transition has a forced source, its destination is forced too. Use the smallest set satisfying these rules. A missing transition by itself forces nothing.

[Reach.lean](Reach.lean) proves an equivalence on the original `ReducesTo` predicate for every table and every budget $k$. All of the following are necessary and together sufficient.

1. The start and every listed source, letter and destination are in range. No source and letter prescribe two different destinations. These requirements include unreachable entries.
2. The forced states can be assigned at most $k$ colors. States of one color agree on acceptance.
3. At forced sources of one color, all listed transitions with the same letter must lead to a common color.

For necessity, every completion reaches the forced states. The [upstream merging lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Merging.lean#L46-L79) supplies the colors. For sufficiency, give every state outside the forced set the unused label $k$. The [verifier](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Membership.lean#L14-L24) checks closure only for labels below $k$. We prove these labels meet every check. The [construction of the two machines](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Membership.lean#L59-L84) then gives the required equivalent completion. In particular, the verifier need never include any extra state to allow for a future choice of missing entries. This recovers the coloring argument in the [one-state gap example](../../v1-audit/165/Inputs.md) because its cycle of specified arcs forces every state.

## Two independent tests

**Transition bounds.** One state, one letter, start zero, no accepting states and the single transition $(0,0,1)$ suffice. The [merging helper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Merging.lean#L46-L56) permits the step function to take every argument to 1, declaring everything reachable and giving everything one color. The real automaton has no state 1. Lean checks that the helper has a witness and that reduction to one state is impossible. It also checks exact equivalence with the helper once the first condition above is imposed. In the [actual membership proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Membership.lean#L160-L185), the range checks are present. This differs from [finding 19](../../v1-audit/165/Automata.md) about nonexistent accepting IDs, which the original definition silently ignores.

**Reachability.** For any $n≥2$ take states $0,\ldots,n-1$, with 0 both the start and sole accepting state. Give every state two transitions. The first counts down by one and fixes zero. The second always goes to zero. Every input word is accepted, so one state suffices. Yet any two states $q<r$ can be told apart by $q$ copies of the first letter. A coloring imposed on every state must use all $n$ colors.

Change just the destination on the second letter at state zero to $n-1$. Now every state is reached by a prescribed path. The same distinguishing words force $n$ states, and the table itself attains that bound. Both tables have the same dimensions, start, accepting list and sorted source-letter pairs. Even the number of words in the encoding is fixed at $6+6n$ including the budget. The jump is as large as possible for a positive number of states.

The [lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata.lean#L112-L149) uses forced paths to named states in the equation construction. Its [decoding step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Equations.lean#L91-L124) proves reachability where it uses it. The [membership direction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Membership.lean#L175-L185) keeps the option of leaving other states uncolored. Neither proof assumes that an arbitrary complete table is reachable from its start.

## Reproduction and scope

With Lean 4.34.1 and the [pinned checkout](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9), use absolute paths.

```sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build RamLinearTime.Automata.Membership
lake env sh "$AUDIT/audit-dec27/reach165/replay.sh" "$SOURCE"
```

The [runner](replay.sh) compares [eleven axiom reports](expected.log). These cover the exact characterization, labels, the invalid destination and both sizes of the valid family directly on the formal definitions. The coding length and the use in the final time bounds are source checks. No RAM simulation or complexity separation is reproved.
