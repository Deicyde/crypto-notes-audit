# Goldreich follow-up · What needed fixing?

> **27 December update.** The [full Note 18 replay passed](https://github.com/Deicyde/crypto-notes-audit/blob/main/final-review/note18.log#L214). This page preserves the earlier, narrower checks. See the [final report](https://github.com/Deicyde/crypto-notes-audit/blob/main/FINAL-REPORT.md#goldreichs-theorem) for the project-wide result.

**Neither finding establishes an error in Note 18’s main theorem.** Finding 69 concerns the range of an intermediate statement. Finding 70 concerns how to read a checker log. I wrote a clarification for the paper, proved the arithmetic needed to support it and added a tool that reports the scope and final result of each run.

The [full Note 18 attempt](results/note18.log) stopped while locating Mathlib, before the verifier reached a proof. The [three new arithmetic proofs](results/ranges.log) passed the authors’ checker as a separate project. Those are different runs.

## Finding 69 · Which values does the proof need?

The [paper’s Theorem 29.11(a)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/tex/proof/uniform.tex#L226-L232) allows β ≤ 2ᵐ. The [formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/General/Statements.lean#L58-L64) requires β + 2 ≤ 2ᵐ. The [authors disclose the difference](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/tex/proof/formal.tex#L19-L22). The [proposed paper patch](paper/scope.patch) puts that qualification next to the proof and explains why it suffices for [the next proposition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/tex/proof/uniform.tex#L263-L276). It leaves the theorem and the existing proof unchanged.

**A concrete example.** Take λ = 12, A = 1 and q = 2. The first choice gives m = ⌊log₂ 12⌋ + 1 = 4. The paper’s upper limit is 16 and Lean’s is 14. The two coefficients give β = 8 and β = 12. Both fit. This illustrates the arithmetic alone.

### What the new Lean proofs establish

The [statements](arithmetic/Applications/Statements.lean) are separate from the [proofs](arithmetic/Range.lean). The variable n in the code denotes the paper’s λ. It can be any natural number above the stated threshold, including values between powers of two.

| Case | Verified range |
|---|---|
| First choice, m = ⌊log₂ n⌋ + 1 | For n ≥ 2^max(3, A+q), both q·m + 2 and (A+q)·m + 2 are at most 2ᵐ. Also n^q ≤ 2^(q·m). The same m works for both coefficients. |
| Second choice, t = ⌊log₂ n⌋ and m = 8rt | For r ≥ 1 and n ≥ 2, the value β = 2^(4t) satisfies n ≤ β and β + 2 ≤ 2ᵐ. |
| A rule that also requires m ≥ M | For n ≥ 2^max(M, max(3, A+q)), all three substitutions satisfy the scale and index conditions. [The transfer proof](arithmetic/Range.lean#L30-L48) works for any property P established under those conditions. |

These are sufficient thresholds for the displayed inequalities. The transfer proof allows P to be a conditional claim, so any remaining premises still have to be met. **It does not prove either omitted endpoint at fixed m.** Neither endpoint is needed to use the construction at the sizes above.

I ran the [Note 17 checker](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/check.py#L106-L131) on this arithmetic project. It separately compiled the statements, replayed the three named proofs and rejected all three planted errors. [The transcript](results/ranges.log) records the three standard axioms and exit code zero. The [typesetting test](paper/test_patch.sh) applied the patch to a temporary copy of the complete paper. [Three draft builds](results/typesetting.log) kept the original theorem numbers and produced no unresolved references.

## Finding 70 · What changed in the checker output?

The [upstream driver](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/check.py#L147-L193) prints results for individual groups before it finishes checking the whole project. The [new wrapper](checker/verdict.py) leaves the driver and Lean replay program unchanged. It waits for the process to finish, preserves its normal exit code and adds a final `CHECK_RESULT` line. It refuses an unfamiliar `check.py` by checking the file against the pinned driver’s SHA-256 digest.

Read `scope` and `project_coverage` together. A successful selected-group run says `not_requested` for project coverage. A failed whole-project run says `not_confirmed` because it may have stopped before reaching the coverage check. Treat a missing summary as an incomplete record. For the whole project, require exit zero, `scope=project`, `status=passed` and `project_coverage=confirmed`.

### Repairing the test case

I reproduced the earlier example in a small arithmetic project. The added statement said 2 + 2 = 4. The checker had no registered proof or use for that statement. I left the statement in place, proved it by direct evaluation and registered the proof as a fifth named theorem. [The integration test](checker/test_verdict.py) performs all edits in a temporary directory.

| Run | Named proofs passed | Scope | Coverage | Exit |
|---|---:|---|---|---:|
| [Original example](results/baseline.log) | 4 | Project | Confirmed | 0 |
| [Extra statement](results/unused-full.log) | 4 | Project | Unconfirmed | 1 |
| [Same files, explicit main group](results/unused-selected.log) | 4 | Selected | Not requested | 0 |
| [After adding and registering the proof](results/repaired-full.log) | 5 | Project | Confirmed | 0 |

**The missing proof was deliberately introduced into this test project.** There is no evidence here of a missing proof in Note 18. The checker correctly rejected the incomplete example. The wrapper makes that result visible even when all the individual proof lines report success.

The [eight integration outcomes](results/tests.log) include the new arithmetic project and three early failures. [Four unit tests](checker/test_exits.py) cover an unusual exit code, termination, interruption and a command explicitly naming every group. Explicitly naming all groups still selects the narrower mode.

## Reproduction

Use Git, Python 3.11 or later, elan with Lean 4.34.1 and its C compiler, pdfLaTeX with the paper’s packages, and a trusted checkout containing upstream revision `a9d52cd52f439085d5bcb306a8c318cd258878e9`. From this directory run

```sh
sh reproduce.sh /path/to/crypto-notes
```

[The script](reproduce.sh) checks the evidence files, compiles the arithmetic, tests the paper patch and reruns the checker examples. It requires no Mathlib download. It does not recompile Note 18. The tests ran on macOS. The [build patch](checker/macos-stack.patch) skips a [Linux stack-limit adjustment](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/build.py#L33-L35) that macOS rejected on this host. It keeps the data-limit operation and leaves Linux behavior unchanged. All test changes are local to temporary copies.

### Running the full upstream check

[The authors’ instructions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/README.md#L80-L107) specify Linux and a compiled Mathlib at [the pinned revision](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lake-manifest.json#L4-L12). The [preparation script](checker/prepare.sh) extracts the four source trees needed by Note 18 into a new directory. It checks that `check.py` and `tools/Replay.lean` are byte-identical to the pinned files. It applies the portability patch only on macOS. Use trusted sources and an isolated environment, as compilation executes Lean code.

```sh
sh checker/prepare.sh /path/to/crypto-notes ./source-copy
shared=./source-copy/notes/000017-index-of-encryption-and-complexity-notes/lean
MATHLIB=/path/to/compiled/mathlib4 python3 -B checker/verdict.py "$shared" pke-from-three-xors
```

My [attempt](results/note18.log) ended with `there is no module Mathlib`. The matching build was unavailable locally, and attempts to fetch the dependency did not complete. The later Linux run completed the replay. None of these checks establishes the hardness assumption.

The patches refer to code and text from [the upstream release](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). Its [MIT notice](UPSTREAM-LICENSE-MIT) is included.
