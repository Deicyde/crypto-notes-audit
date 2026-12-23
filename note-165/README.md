# Note 165 · What changes when the input requirements are enforced?

We added the missing requirements to the statements, then checked the resulting proofs against the original Lean modules at [a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime). Both lower bounds survive. One omission changes the minimum resources in Theorem 1.3 by an unbounded factor across exponents.

| Question | Checked answer |
|---|---|
| Can the missing width requirement matter when the original program accepts some inputs and rejects others? | Yes. At every integer exponent d ≥ 3 the least multiplier changes from **2 to d** in one library example and from **1 to d** in a different in-memory example. |
| Can every test name become indistinguishable even in the narrowest possible solution? | Yes. In the library example at suitable lengths, every minimum-width verifier can reach a vanishing fraction of the certificate. It suffices to run test 0 on a suitably padded prefix. |
| Can the authors' speedup still be proved with full access to all the arguments? | Yes. Both machine models now have checked statements with explicit readback guarantees. |
| Does the automaton lower bound need malformed inputs? | No. Correctness and speed are needed only on valid inputs with no repeated transition keys. |

## Finding 16 · Verifier width

The [detailed proof](fits/README.md) identifies the two concrete programs and gives matching upper and lower bounds **over all candidate verifiers** for each one. In the library model, at n = 3 and time 64, all minimum-width witnesses read the time as zero. None can distinguish any test name. For larger inputs the invisible part of the certificate can approach 100%.

A verifier may be wider. The strengthened [library theorem](fits/FitsLibrary.lean#L60) and [in-memory theorem](fits/FitsMemory.lean#L59) retain the authors' construction, expose its existing room estimates and prove that all arguments are recoverable. Both proofs also recover the original theorem by dropping the extra guarantees. The omission has a measurable effect on permitted witnesses. The deterministic versus nondeterministic time separation remains intact.

## Finding 19 · Restrict the lower bound to valid automata

The [original example](../follow-up/Further-review.md#2-note-165-silently-ignores-a-nonexistent-accepting-state) showed that declaring a nonexistent accepting state need not invalidate an encoding. The [upstream lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata.lean#L112-L148) rules out a fast deterministic solver required to give the right answer on the full language. That alone leaves open whether a solver could be fast and correct on every valid instance.

Our [strengthened_natural_problem](Promise.lean#L317-L346) closes this gap for the following precise input restriction.

- The target size is positive and at most the declared number of states. The alphabet is nonempty.
- The start state and every accepting state exist. The accepting list has no duplicates.
- Every transition has in-range source, letter and destination. Each source and letter occurs as a pair at most once.

The solver can behave arbitrarily on all other inputs. Even with this freedom, no deterministic word RAM solves the restricted problem in time o(n√(log* n)), where n counts input words. The upper bound is the original nondeterministic linear-time algorithm for the full language. We do not claim a new algorithm that detects all invalid encodings within that bound.

### Why the reduction still works

The old reduction prints five transitions per equation. Two depend only on a constant index and are printed repeatedly. Removing repeats after generating the list could itself cost time. The [new construction](Promise.lean#L58-L114) instead prints the fixed rows once, then three transitions for each equation. A [direct indexing proof](Promise.lean#L218-L255) lets the reduction compute any entry in constant time under the original model.

With C constants and S equations, the transition count falls from 5S to 2C + 3S. The generated systems always have S ≥ 20C. That removes **at least 38% of the transition entries**, without changing which completions are allowed. The percentage concerns entries only. The total input length goes from 6 + 15S to 6 + 6C + 9S words, including headers.

[Every output](Promise.lean#L257-L315) of the revised reduction meets the restrictions, on both yes and no instances. This is necessary because an unrestricted solver could otherwise be called on an invalid no instance. The [transfer proof](Promise.lean#L323-L337) turns a hypothetical fast solver on the restricted inputs into a fast solver for every nondeterministic linear-time language. That contradicts the original separation theorem.

## Reproduction

With Lean 4.34.1, use a clean checkout of the upstream revision linked above. From its root run the following, setting AUDIT to the absolute path of this audit repository.

```sh
SOURCE="$PWD"
cd notes/000017-index-of-encryption-and-complexity-notes
lake exe cache get
lake build RamLinearTime.Automata RamLinearTime.InMemory.Speedup
lake env sh "$AUDIT/note-165/replay.sh" "$SOURCE"
```

For an existing build, set LEAN_PATH to the compiled upstream dependencies and run the same shell script directly. The [runner](replay.sh) regenerates adapted proof files from the pinned Git objects, compares them byte for byte, compiles seven modules in a temporary directory and compares the axiom reports with [the recorded output](expected.log). None of the reported proofs uses an admitted fact. The upstream sources remain unchanged.
