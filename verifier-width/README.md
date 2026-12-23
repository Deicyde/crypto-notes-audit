# Note 165 · The verifier’s width and the automaton’s input

**The omissions affect real answers. The speedup and the lower bound for automata both survive the repairs.** Five Lean declarations check the strengthened statements using the upstream definitions. Separate written proofs show why the omissions matter even with fixed source programs and fixed verifiers.

| Report | Main result |
|---|---|
| [Review of the theorem and timing](Review.md) | The witnesses already fit. Delaying the source by one step repairs the convention that makes the final instruction free. |
| [Two interfaces](PowerOnly.md) | Either interface can require the wider word, even at power-of-two deadlines, if argument fit is dropped. Restoring fit removes both discrepancies in these examples. |
| [All integer deadlines](Deadlines.md) | The total length can reveal a fact that the truncated time alone cannot. The proof bounds how often late first acceptance is possible. |
| [Sharp exception count](Endpoints.md) | One fixed program reaches the upper bound to leading order. It first accepts on exactly the final allowed step at each selected length. |
| [Clocks that force full width](Clocks.md) | For every time exponent of at least two, some source forces that multiplier without any explicit fit condition. |
| [Automaton repair](Automata.md) | Rejecting nonexistent accepting states preserves both bounds. A further written reduction eliminates repeats and guarantees that each state appears as a source. |

## Reproduction

Run `bash check.sh` with Python 3.10+ to verify all hashes and six finite tests. For the Lean declarations, set `SOURCE` to the absolute path of a Git checkout at `a9d52cd52f439085d5bcb306a8c318cd258878e9`, and `HERE` to this folder’s absolute path. With the pinned Lean 4.34.1 toolchain and the project's dependencies, run

~~~sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake build RamLinearTime.Automata RamLinearTime.InMemory.Speedup RamLinearTime.Speedup
lake env bash "$HERE/check.sh" "$SOURCE"
~~~

With matching dependencies already on `LEAN_PATH`, run `bash check.sh "$SOURCE"` directly. This checks six Python and two Lean logs. The audit rebuilt the 95 upstream modules in the dependency closure against an existing Mathlib build, then ran the generated modules with warnings treated as errors. It did not rebuild the entire repository. The Lean checks cover the declarations in [wide.log](wide.log) and [strict.log](strict.log). The exceptional-length counts and the comparisons of minimum word widths are written proofs with finite tests.
