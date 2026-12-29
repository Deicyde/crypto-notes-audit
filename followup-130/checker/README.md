# A predicate can count as covered through a proof of its negation

We ran the original checker four times on a small arithmetic project. Each time the project had the same four named theorems. In every run the checker replayed the four proofs and rejected its three negative controls. Only one whole-project run succeeded.

The distinction is in the [coverage check][coverage]. A predicate with an argument counts as mentioned if it occurs in the type of a registered supporting theorem. For a closed proposition the checker instead looks under the named theorem statements. Neither test requires the occurrence to be positive.

## Four whole-project runs

The [fixture](check.py) extends the [earlier arithmetic project](../../goldreich-verification/fixture). In the first pair we defined `Test n` to mean $n+1=n$. A separate file proves `∀ n, ¬ Test n`. In the second pair we used the closed proposition $1=0$ and proved its negation. The four named statements do not mention either version. The extra theorem is present in both variants of each pair. Only its listing as a step changes.

| What we added | Registered as a step | Whole-project outcome |
|---|---|---|
| Predicate with one argument | Yes | [Passed](predicate-listed.log) |
| Same predicate | No | [Uncovered](predicate-unlisted.log) |
| Closed proposition | Yes | [Uncovered](closed-listed.log) |
| Same proposition | No | [Uncovered](closed-unlisted.log) |

The [replay program][type] starts at a theorem’s type and follows definitions. It adds the definitions to the mentioned set before [skipping the rest of the coverage work for proof-only steps][mention]. The [Python driver][driver] rejects any remaining open item at the end of the whole-project check. An unlisted theorem can still be replayed as an additional theorem of a loaded module.

The successful run proved the **negation**, exactly as its type says. The result shows why a coverage report alone cannot tell us what was proved about each predicate. This is a synthetic test of reporting semantics. We found no false arithmetic proof and make no claim that the fixture occurs in the upstream projects.

## Reproduction

From this directory run `python3 -B check.py /path/to/crypto-notes` and compare with [check.log](check.log). Use Lean 4.34.1 via elan. Add `--save /path/to/new-directory` for fresh transcripts. Timings and concurrent message order can vary. The script uses a temporary folder and retrieves the checker, builder and replay code from pinned Git objects. On macOS it omits the Linux stack-limit adjustment in the temporary builder and runs the checker in a sandbox. The checker and Lean replay code remain byte-for-byte unchanged. Only the standard library is needed for the test.

[coverage]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/tools/Replay.lean#L344-L353
[type]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/tools/Replay.lean#L286-L306
[mention]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/tools/Replay.lean#L326-L334
[driver]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/check.py#L156-L193
