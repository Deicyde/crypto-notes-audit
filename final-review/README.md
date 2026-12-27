# Reproducing the final specification review

[Report](../FINAL-REPORT.md) · [All 93 decisions](REGISTER.md) · [Original findings](../FINDINGS.md)

The source is [anthropics/crypto-notes at a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). The 93 decisions are human-readable assessments of existing evidence. The checks below verify the underlying counts, selected experiments and proof transcripts. They cannot decide whether a formal statement means what an author intended.

## 1. Match the source inventory and decisions

From the audit repository root, with Git and Python 3.10 or later, run

```sh
SOURCE=/path/to/crypto-notes
python3 final-review/check.py "$SOURCE"
```

The [expected output](coverage.log) records the results. The script reads the pinned Git objects directly. It compares per-note file counts, matches each project, group, role and name against the [theorem map](../results/map-all.tsv), and checks for the recorded short names at the linked lines. For an attribute before a declaration it also looks at the next line. Six generated supporting steps point to the generating definitions. The script verifies the 93 IDs, their primary evidence paths and the counts by disposition.

The map covers entries listed in the paper projects’ `project.json` files. Other declarations, files in compressed archives and projects with different registration systems do not enter the 3,060 count. The standards build figure comes from the [earlier module list](../rebuild/built.txt). This check does not recompile those 242 modules.

## 2. Repeat the selected checks

With a clean checkout of the pinned source, run

```sh
sh final-review/reproduce.sh "$SOURCE"
```

The [runner](reproduce.sh) compares two [standards reports](../note-014/readings/), five [processor recounts](../note-015/logs/), the processor CSV and three [Note 173 calculations](../v1-audit/173/README.md) against the saved results. It also checks the published Goldreich transcript and tests that altered or incomplete copies are rejected. It reads the published processor records. It does not rerun hardware experiments. The [review transcript](review.log) records the outcome.

For the two separate Goldreich checks, use Lean 4.34.1 through elan and the [paper build prerequisites](../goldreich-repairs/paper/test_patch.sh).

```sh
sh goldreich-verification/reproduce.sh "$SOURCE"
sh goldreich-repairs/reproduce.sh "$SOURCE"
```

Both individual runs completed. The [first transcript](source-checks.log) covers the source map, the last logical step and three checker cases. The [second transcript](repair-checks.log) covers the arithmetic proofs, proposed paper clarification and eight verdict tests. Two later attempts to repeat everything together on the same busy Mac reached the 240-second timeout on the small arithmetic fixture. Those incomplete attempts yielded no verdict. The fixture is separate from the Linux Note 18 job.

The [separate Linux workflow](../.github/workflows/reviewed-proofs.yml) runs the audit’s additional proofs for [Note 160](../note-160-strict/README.md#reproduction) and [Note 174](../note-174-automation/README.md#reproduction) using each project’s own build dependencies. The [completed run](https://github.com/Deicyde/crypto-notes-audit/actions/runs/52142193844/job/161233515541) at [a4dd76b](https://github.com/Deicyde/crypto-notes-audit/commit/a4dd76ba9dcf9f5f5e889ee6e2ee0457a8f9698e) passed both steps on 27 December. After stripping the GitHub timestamp prefix, each printed transcript matched its stored file byte for byte.

| Audit proof | Modules compiled by the audit script | Axiom reports | Transcript |
|---|---:|---:|---|
| Note 160, strict alternation | 21 | 130 | [155 lines](../note-160-strict/expected.log) |
| Note 174, proof search | 6 | 53 | [59 lines](../note-174-automation/expected.log) |

In the [first run](https://github.com/Deicyde/crypto-notes-audit/actions/runs/52140930403), both dependency builds succeeded. Under `lake env`, the native Lean executable read the toolchain selector as an additional filename. [The fix](https://github.com/Deicyde/crypto-notes-audit/commit/a4dd76ba9dcf9f5f5e889ee6e2ee0457a8f9698e) passes that selector to elan. The proofs, expected outputs and compiler flags were unchanged.

For the other individual proofs, use the linked reports in the [register](REGISTER.md) and the [reproduction index](../REPRODUCING.md).

## 3. Replay all of Goldreich’s Note 18

**Passed.** The [Linux job](https://github.com/Deicyde/crypto-notes-audit/actions/runs/52140149132/job/161226969913) ran from 16:48:18 to 17:40:34 UTC on 27 December 2026. It used [this workflow revision](https://github.com/Deicyde/crypto-notes-audit/blob/80952db0fa28029b9c8f82701c9a18d340925d97/.github/workflows/goldreich.yml). The [version record](versions.log) includes the upstream and Mathlib commits and the hashes printed for the driver, build script, kernel replay program and verdict wrapper.

The [build transcript](build.log) and [checker transcript](note18.log) preserve the output of the two commands in order, with the GitHub timestamp prefixes removed. Both report the same 1,408 modules because the checker can reuse matching products of the preceding build. The 37 modules in the second compilation were built in an empty statement directory. The [main theorem entry](note18.log#L42) records 22,820 replayed declarations. Counts on later lines can be zero when declarations are already present. Adding those numbers across groups would count shared work more than once.

To repeat just the [transcript check](replay-summary.log), run

```sh
python3 final-review/check_replay.py final-review/note18.log
```

The earlier [macOS attempt](../goldreich-repairs/results/note18.log) lacked a compiled Mathlib. During this review we stopped a duplicate local build under memory pressure and canceled the [first Linux job](https://github.com/Deicyde/crypto-notes-audit/actions/runs/52138695195) after confirming that the replacement had installed its dependencies. The completed run above supplies the verdict.

Use the manual [Linux workflow](../.github/workflows/goldreich.yml) or run the following in an isolated Linux environment. The full run uses the upstream checker unchanged. The [wrapper](../goldreich-repairs/checker/verdict.py) verifies the driver hash and reports its exit code and scope. It adds no proof steps. The workflow requests neither repository write permissions nor a persistent scheduled run.

```bash
set -euo pipefail
AUDIT="$PWD"
SOURCE=/absolute/path/to/clean/crypto-notes
test "$(git -C "$SOURCE" rev-parse HEAD)" = a9d52cd52f439085d5bcb306a8c318cd258878e9
RUN=$(mktemp -d)
sh goldreich-repairs/checker/prepare.sh "$SOURCE" "$RUN/source"
git clone --no-checkout https://github.com/leanprover-community/mathlib4.git "$RUN/mathlib"
git -C "$RUN/mathlib" checkout --detach d13f23b723b8a846827a245b89c10fc7d3f11612
(cd "$RUN/mathlib" && lean --version && lake exe cache get)
DRIVER="$RUN/source/notes/000017-index-of-encryption-and-complexity-notes/lean"
JOBS=4 OUT="$RUN/out" MATHLIB="$RUN/mathlib" \
  python3 -B "$AUDIT/goldreich-repairs/checker/verdict.py" "$DRIVER" pke-from-three-xors \
  2>&1 | tee "$RUN/note18.log"
python3 "$AUDIT/final-review/check_replay.py" "$RUN/note18.log"
```

The [authors’ instructions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/README.md#L80-L107) describe the trust assumptions and memory requirements. Each Lean compilation can run code from the inputs. Use isolated execution for untrusted sources. The workflow starts with a fresh output directory and runs the upstream build before invoking the checker. The checker reuses matching build products from that same job. The authors’ driver compiles proof dependencies, separately compiles the statement side, replays declarations with Lean’s kernel, checks coverage and runs three deliberately invalid cases.

The [transcript check](check_replay.py) requires a successful whole-project verdict, all four groups, the named theorem and statement pairs, all registered supporting steps, only permitted axioms and rejection of all three invalid cases. It checks a supplied transcript. It cannot authenticate the transcript or replace a real run. Always check the job’s final status.

| Note 18 group | Named theorems | Registered supporting steps |
|---|---:|---:|
| main | 3 | 74 |
| general | 12 | 35 |
| quantum | 2 | 13 |
| kinder | 5 | 12 |
| **Total** | **22** | **134** |

The [dependency trace](../goldreich-verification/trace/imports.log) counts shared modules once. The four groups overlap substantially. The three arithmetic proofs for finding 69 belong to an independent audit project and are excluded from this table.
