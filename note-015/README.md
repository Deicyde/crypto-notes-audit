# Reproducing the note 15 processor audit

[Read the findings](Processor-review.md) · [Inspect the outputs](logs/)

Use Python 3.11 or newer, Lean 4.34.1, Git, a POSIX shell and awk. The checks read the source checkout and run its test utilities. They require neither Arm hardware nor a cross-assembler, emulator, Mathlib or full Sail build. Use a clean source checkout at the pinned revision. From the root of the audit repository, run

```sh
git clone --filter=blob:none --no-checkout https://github.com/anthropics/crypto-notes.git source
git -C source sparse-checkout set notes/000015-processor-model tools
git -C source checkout --detach a9d52cd52f439085d5bcb306a8c318cd258878e9
(cd note-015 && shasum -a 256 -c SHA256SUMS.txt)
sh note-015/run.sh source
```

If a full checkout already exists, use its path as the last argument to [run.sh](run.sh). The script prints a new temporary directory for the build and logs, and stops on a failed assertion. The [build script](build.py) copies the original comparison tools and 42 imported Lean modules there. It compiles each module in dependency order with one Lean worker. A fresh directory avoids a dependency on any existing build. The outputs in this archive omit binary build products and hardware records.

| Check | Evidence |
|---|---|
| [ParseCheck.lean](ParseCheck.lean) | Runs the original full parser with a regression assertion. Proves the offset rejection in Lean’s kernel. The published count is a separate argument in the report. |
| [replay.py](replay.py) | Reconstructs the 32-form Arm list, checks three published rows, runs the parser and sends synthetic records through the original comparator and awk formatter. |
| [form_counts.py](form_counts.py) and [control_parser.py](control_parser.py) | Regenerate the x86 controls, identify unchanged and unmodeled cases and count exact repetitions in the Arm lists. |
| [count_mutations.py](count_mutations.py) | Reconstructs the 360 edited files in memory, compares them with the published log and separately groups Sail edit instructions and proof targets. Does not rerun the mutation suites. |
| [prefix_coverage.py](prefix_coverage.py) | Independently enumerates possible x86 byte sequences at the start of the sweep and checks the required suffixes for two supported instructions. |
| [bytes_check.py](bytes_check.py) | Checks the published record, runs its validator and exercises the comparator with three synthetic examples. |
| [decoder_counts.py](decoder_counts.py) | Recounts the two summary rows and sends four known instruction encodings to the original decoder and text parser. |
| [tally.py](tally.py) | Extracts 28 baseline rows into [a CSV](logs/processor-counts.csv), excluding mutations, emulators and the separate byte tests. |

The specific raw hardware outcomes were not independently recreated. The per-row arithmetic and attribution use the checked-in test lists, run settings and published summaries. A later upstream revision may change assumptions, line numbers or counts.
