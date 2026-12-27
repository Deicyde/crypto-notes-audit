# Goldreich · How far did the independent check get?

> **27 December update.** The [full Note 18 replay passed](https://github.com/Deicyde/crypto-notes-audit/blob/main/final-review/note18.log#L214). This page preserves the earlier, narrower checks. See the [final report](https://github.com/Deicyde/crypto-notes-audit/blob/main/FINAL-REPORT.md#goldreichs-theorem) for the project-wide result.

**The final step of Theorem 10.2 checks in isolation.** I also matched all 22 named theorem headers to 22 different proposition definitions in the registered statement files. No mismatch surfaced in those checks. This first check treated the preceding results as hypotheses.

[Statement and assumptions explained](https://github.com/Deicyde/crypto-notes-audit/blob/19ff4a5cbb110f0975c19351330815c4dcce83a1/proof-followups/goldreich/README.md) · [Map of all 22 named results](trace/Registry.md) · [Checker experiment](#finding-70--what-does-a-pass-line-establish)

## What I checked on Note 18 itself

The [last two lines of the proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/Main.lean#L53-L54) take the more general result, apply it to the five-bit rule, and supply two facts about that rule and its output count. I wanted to check that this step actually delivers **both** advertised implications, with the right premise attached to each.

[The extraction script](compose/specialize.py) reads four declarations from the pinned Git revision. It takes [`GivesPublicKeys`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/Definitions.lean#L62-L64), [`MainTheorem` and `ForAnyPredicate`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/Statements.lean#L12-L16) and the final proof term. It makes them local bindings, preserving their bodies. I wrote out [the expected conclusion](compose/Specialize.lean#L23-L29) independently. Lean 4.34.1 accepted [the resulting proof](compose/Specialize.lean#L30-L61).

The check uses abstract meanings for the component predicates. It takes three results as inputs, just as the last step does.

1. The implication for every eligible predicate.
2. The five-bit rule is balanced, meaning exactly half its possible inputs give 1.
3. The chosen output count meets the growth condition for every positive d.

[Lean reports no axioms](compose/Specialize.log) for **this logical step**. The three inputs are hypotheses in the statement being checked. They still require their own proofs. Likewise, the assumption about reversing Goldreich’s function remains a premise in the conclusion. The [upstream documentation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/README.md#L13-L20) explains why a list of foundational axioms does not list the mathematical assumptions of an implication.

## How much code is involved?

| Starting point | Local source files, including the starting modules |
|---|---:|
| Headline statement | 16 |
| Headline proof module | 977 |
| Entire `main` group | 1,078 |
| All four groups and the rest of the project | 1,408 |

The headline proof reaches 665 files in Note 18, 223 in Foundations, 80 in Shared and 9 in Bridges. The [earlier scan](https://github.com/Deicyde/crypto-notes-audit/blob/19ff4a5cbb110f0975c19351330815c4dcce83a1/proof-followups/goldreich/metadata.log) counted 664 Note 18 files because it stopped at Bridges. Following a [translation import](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/Translation/Conclusions.lean#L1-L4) through [the shared bridge](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/bridges/Bridges/ThreeXors/Conclusions.lean#L1-L4) adds one more Note 18 file.

The [complete local import trace](trace/imports.log) still reaches no `Paper.General` module from the headline proof. The separate `kinder` group accounts for all 65 imported files from Note 53. This is a count of source files. A single file can contain many declarations unrelated to a particular proof. Lean, Mathlib and their external packages are outside these counts.

I [reapplied the source filters](trace/preflight.py) from the pinned [build script](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/build.py#L26-L69) and [checker](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/check.py#L106-L122). All 1,408 files passed. The 15 files flagged as containing executable Lean code were registered and cleared the checker’s source restrictions. All 37 files used across the separate statement builds passed the applicable [trust, flag, tactic and notation checks](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/check.py#L75-L88). See [the output](trace/preflight.log). These are text checks. Only elaboration and kernel replay can test the compiled proofs.

## Finding 70 · What does a PASS line establish?

**A run can print four `PASS` lines, `DONE bad=0` and `GROUP main … passed`, then correctly fail its final check.** I reproduced this on a separate arithmetic project with one group. The experiment illustrates what the log messages mean. It does not show that any Goldreich statement was omitted.

I used the [four arithmetic results from finding 69](fixture/BoundsReview/Bounds.lean), gave each one a [separate named statement](fixture/BoundsReview/Statements.lean), and ran the checker that [Note 18 directs readers to use](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/README.md#L88). Then I added just one extra statement, `def BoundsReview.Unused : Prop := 2 + 2 = 4`, without adding a theorem that proves or uses it.

| Project and command | Named proofs passed | Built-in faulty examples rejected | Group passed | Process exit |
|---|---:|---:|---|---:|
| [Original project, full check](receipts/baseline.log) | 4 | 3 | Yes | 0 |
| [Extra statement, full check](receipts/extra-full.log) | 4 | 3 | Yes | **1** |
| [Same extra statement, only `main` requested](receipts/extra-group.log) | 4 | 3 | Yes | 0 |

The last two runs reported the same group identifier. Their difference was the scope of the command. The full run correctly reported that nothing proves or uses `BoundsReview.Unused`. The narrower command omits the final project-wide coverage requirement, even in a project with only one group.

[The replay program](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/tools/Replay.lean#L305-L327) prints a result for each named theorem before [the remaining theorem and axiom checks](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/tools/Replay.lean#L344-L357). Then [the Python driver](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/check.py#L155-L193) checks the group, the three negative controls and, for a whole project, any uncovered statements. It [selects whole-project mode](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/check.py#L106-L125) when the command includes no group names. The behavior is consistent with that design.

**When reading a verification claim, ask for the command, source revision, complete log and final exit status.** For the full project, [the documented command](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/README.md#L88) ends with `pke-from-three-xors`. Adding `main` requests a narrower run. The [three controls](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/check.py#L171-L176) use the first named theorem in the first selected group. By default that is [`ThreeXors.Paper.main_theorem`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/project.json#L20-L37). The larger [checker self-test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/selftest.py#L1-L29) uses a separate example project.

## Reproduction

Use Python 3.11 or later, Git, elan with Lean 4.34.1 and its C compiler, and a trusted, clean checkout at `a9d52cd52f439085d5bcb306a8c318cd258878e9`. From this directory run

```sh
sh reproduce.sh /path/to/crypto-notes
```

[The script](reproduce.sh) checks the archive contents, repeats the import and source checks, rebuilds the theorem map and the standalone Lean proof, then reproduces [all three checker outcomes](checker.log). To retain fresh transcripts, run `python3 -B run_fixture.py /path/to/crypto-notes --save new-logs` with a new destination. Raw timings and ordering of parallel checks may vary. The archived transcripts end with the exit status recorded by [the runner](run_fixture.py).

I ran this on macOS with the pinned `check.py` and `tools/Replay.lean` unchanged. In the temporary copy of [`build.py`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/build.py#L33-L35), the runner omits the Linux stack-limit adjustment on macOS because the OS rejected it. It retains the data-limit setting. The arithmetic project uses the Lean standard library. The checker processes on macOS ran with network access denied and writes limited to a temporary directory and the null device.

**Limits of this earlier run.** I did not complete a full Note 18 replay on that machine. The [documented Linux procedure](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/README.md#L80-L107) requires a particular compiled Mathlib revision. I could not obtain that build here. I found the checker registration and source in the pinned tree, but no saved full transcript for the headline theorem there. That says nothing about whether the authors ran it. This review does not evaluate the underlying hardness assumption.
