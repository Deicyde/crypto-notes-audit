# Note 165 · Which answers change when an accepting state does not exist?

**Finding 19 affects an entire decision problem with the same time bounds as [Theorem 1.1][intro].** Suppose we change only one rule in the [formal automata problem][natural], rejecting inputs that list an accepting state outside the declared range. On which inputs does the answer change? [Impact.lean](Impact.lean) shows that answering this question admits a linear-time nondeterministic algorithm, yet no deterministic word RAM solves it in $o(n\sqrt{\log^* n})$ time. The repaired problem also has both bounds.

The [paper][intro] describes a partially specified automaton. It does not specify what to do with every malformed list. The discrepancy concerns which words receive a yes answer if we choose the range check. **The separation and the lower bound on valid automata survive.** This sharpens [the earlier finding](../../follow-up/Further-review.md#2-note-165-silently-ignores-a-nonexistent-accepting-state).

## A single nonexistent state

Consider an input with $s$ states numbered from $0$ through $s-1$. Insert $s$ as the first accepting state and increase the list length by one. Keep the target size, declared number of states, alphabet, start and all transitions unchanged. The encoding grows by one word. Every number still fits the [word input format][input].

| Original input | With the extra ID | Source answer on both | Answer after the range check on the modified input |
|---|---|---|---|
| `[1,1,1,0,0]` | `[1,1,1,0,1,1]` | Yes | No |
| `[1,2,1,0,1,1,0,0,1]` | `[1,2,1,0,2,2,1,0,0,1]` | No | No |

The first automaton can reject every string. In the second, state zero rejects the empty string, but the given transition leads to accepting state one after one letter. No one-state automaton can do both. The extra ID changes neither argument. The [source definition][source] asks only which **existing** states are listed. Every completion before the insertion is still a completion afterwards and conversely.

## Why the changed answers are hard to recognize

Write $A$ for the original language. Let $F$ require both membership in $A$ and in-range accepting IDs, as in the [previous repair](../../verifier-width/Automata.md). The set of words where the answer changes is $D=A\setminus F$. The Lean names are `AutomatonReduction`, `Fixed` and `Delta`.

* `only_one`, `unchanged` and `transfer` prove the insertion works on **every** [strict input](../../note-165/Promise.lean#L256-L259), including no instances. Each resulting list has exactly one bad ID. The header gives the right length, all other IDs refer to distinct existing states and the transitions have distinct keys.
* `writer` implements the transformation in the source RAM framework. On the resulting inputs, $F$ always says no. Membership in $D$ therefore recovers the **original answer on the unmodified input**. A fast solver even just on the family defined by `OneError` would contradict the [lower bound on strict inputs](../../note-165/Promise.lean#L316-L346). The proof of `separates_on_error` requires neither correctness nor a running-time bound elsewhere. This restricted claim is checked in the library convention.
* Detecting an invalid ID itself takes deterministic linear time. The nondeterministic verifier for $D$ checks that such an ID occurs and verifies the original yes answer. It still requires the exact code equality, so it cannot accept a truncated list on the strength of a bad ID alone. This uses a [specific test and verifier][guess], with no general assumption about taking differences of languages.

The theorem `main_effect` proves the identity for $D$ and both time bounds for $D$ and $F$ on the entire input domain, in both RAM conventions. The hard question is whether the original problem accepts **despite** the bad ID. A solver implementing the repair can reject all of these modified inputs immediately after detecting the fault.

## Two codes differing in one word

For every pair above we can make a **valid neighbour at the same length**. Leave the augmented accepting list in place and change only the number of states from $s$ to $s+1$. The extra accepting state now exists. In the first example, compare `[1,1,1,0,1,1]` with `[1,2,1,0,1,1]`. Only the second word differs. The source answers yes on both. The range check changes the first answer.

[Adjacent.lean](Adjacent.lean) proves the general statement. The source always gives the same answer on these two inputs. The range-checked answers differ exactly when the initial strict input was a yes instance. So the hard family can be placed one word away from valid codes, without adding any further words to the pair.

Why can adding a real accepting state never help in this construction? No *specified* transition mentions it. A completion might nevertheless reach it, so simply deleting that state from a completed automaton would leave a gap in the argument. The [source labelling criterion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Membership.lean#L15-L79) gives a way around this. A successful assignment of labels on the larger input restricts to all the required constraints on the old states. Conversely, a successful labelling on the old states extends by marking the new state as unused. The theorem concerns the existence of some completion in each direction.

The neighbour argument starts with a **legal strict input**. The promise `OneError` in the lower bound can also describe outputs for which removing the inserted state leaves an illegal word sequence. For example, `[1,5,1,0,1,5]` has six words. Removing the invalid accepting state would leave a five-word sequence containing 5. Increasing only the state count would put 6 in a six-word sequence. Both violate the input length rule. This boundary example follows by inspection.

## A stricter convention for the full input

We also checked a [more restrictive format](../../note-165/Promise.lean#L5-L16). In particular, two copies of the same transition can reasonably be read as giving the same information twice. Our strict convention rejects them.

The header `[1,1,1,0,0]` requests one state, declares one state and one letter, starts at state zero and lists no accepting states. Append the same loop `[0,0,0]` exactly $m$ times.

| Number of copies | [Original language][source] | Strict language |
|---|---|---|
| 0 | Yes | Yes |
| 1 | Yes | Yes |
| 2 or more | Yes | No |

In the original definition one and the same transition satisfies all copies. In the strict format a source and letter may occur together at most once. [Format.lean](Format.lean) proves `changed` for every $m$ using the source language. These inputs have $5+3m$ words and pass every other requirement in [`Proper`](../../note-165/Promise.lean#L5-L16). The theorem `invalid_final` checks the first modified input in the table directly against the original and strict languages.

## What the check guarantees

The input domain still consists of [legal word sequences][input]. For the format test we require the following.

* The list must be exactly the target size followed by an automaton code, with no incomplete triple. The target size is between one and the number of states. The alphabet is nonempty.
* The start and all accepting states exist. An accepting state may appear only once.
* All three fields of each transition are in range. No two rows have the same source and letter, even when the destinations agree.

The original [parser and label checks][membership] already verify parts of this specification. To check the additional uniqueness constraints, [KeyCheck.lean](KeyCheck.lean) uses the original [dictionary routine][lookup]. A source and letter have to determine the **position of their row**. If a row is repeated, its two positions differ. The same method works for each accepting state. The RAM can address the dictionary with a pair of input words encoded as a number less than $n^2$ for input length $n$. There is no loop over all possible pairs.

[Format.lean](Format.lean) verifies the exact equivalence with `StrictInput`, including invalid inputs. The proof of `valid_linear` produces a deterministic linear-time decider. The proof of `strict_linear` combines the check with [the original guessing procedure][guess] to give a nondeterministic linear-time algorithm, with every branch halting in the time bound. The new language is exactly the intersection of the original language with the valid codes.

For the other direction, a fast deterministic solver for that intersection would be correct and fast on every strict code. This contradicts the [previously checked lower bound](../../note-165/Promise.lean#L316-L346), recompiled here with the original dependencies. Thus no deterministic word RAM decides the intersection in $o(n\sqrt{\log^* n})$ time. The theorem `repaired` gives all three conclusions in both machine conventions. It uses the [compiler into the in-memory model][oflib] for the two algorithms and [the reverse simulator][onlib] for the lower bound. Here the algorithms have obligations on the whole input domain. The conclusion uses the precise format above. An arbitrary rule for invalid inputs need not have such an efficient validator.

## Replay

Use the pinned source at `a9d52cd52f439085d5bcb306a8c318cd258878e9`, Lean 4.34.1 and Python 3.10 or later. Substitute absolute checkout paths.

~~~sh
SOURCE=/path/to/crypto-notes
AUDIT=/path/to/crypto-notes-audit
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build RamLinearTime.Automata RamLinearTime.InMemory.OfLibrary
lake env sh "$AUDIT/audit-dec27/format165/replay.sh" "$SOURCE"
~~~

The [preparation script](prepare.py) checks the digest of the earlier reduction and makes three proof-only edits for strict linting. It removes two unused simplifier arguments and simplifies one tactic sequence. The [runner](replay.sh) checks [40 Lean dependency reports](expected.log), including ten from the earlier reduction, against a [fresh replay](verified.log). The first run compiled the files separately. The replay moves their external imports to the top of one new module, keeping each file’s proof body in its own section. [samples.py](samples.py) compares eight short inputs and all loop counts through 512. The [sample log](samples.log) uses 1 for yes. The first eight cases and loop tests use targets large enough to copy the completed automaton.

An independent calculation then tests **300,972 pairs**. For one to three states and one or two letters it covers every start, set of accepting states, deterministic partial transition table and target size from one through the declared state count. It uses a canonical order for the rows and accepting states. It enumerates completions and minimizes their reachable parts on the original input. On the modified input it enumerates [state labels](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Membership.lean#L13-L22). Both computations gave the same 235,884 yes and 65,088 no answers. Every modified input failed the range check. The same test confirmed that raising only the state count by one restored validity and preserved the source answer in every case.

[natural]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L25-L31
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/intro.tex#L11-L21
[source]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions.lean#L165-L183
[input]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions.lean#L25-L34
[membership]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Membership.lean#L122-L173
[lookup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Programming/Lookup.lean#L34-L70
[guess]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Membership.lean#L175-L189
[oflib]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/InMemory/OfLibrary.lean#L524-L542
[onlib]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/InMemory/OnLibrary.lean#L187-L228
