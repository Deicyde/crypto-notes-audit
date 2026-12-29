# Note 90 · What counts as having named a submission?

Both graders supplied a name for all 125 competition entries. [Section 5][paper] says both graders named every submission **correctly**. The Lean proof checks that each answer contains text. I replaced all 250 answers with strings that match none of the design names. The original Lean transcription program produced [exactly the same file][log], down to the last byte.

## What the theorem sees

The [CSV documentation][csv] identifies the two reports. The [writer][writer] converts each grader’s `rec` answer to a Boolean with `isFilled`. The [record][record] calls this field `named`. The [proposition][claim] requires both flags for every submission and counts 419 of 478 proposals with both flags. The [proof][proof] computes that proposition in the kernel. There is no guessed name left in the record to compare with the design’s name.

The [upstream transcription test][test] compares the program’s output with the stored Lean file. The test correctly detects a change in whether the field is empty. It cannot detect a change from one nonempty name to another. The authors [explicitly distinguish][limits] checking the counts from verifying the underlying observations.

## Experiment

I ran the pinned writer in an isolated temporary directory. These were the results for all 603 rows.

| Input to the writer | Lines of the stored Lean file that changed |
|---|---:|
| Original files | 0 |
| CSV parsed and written again without editing values | 0 |
| All 250 submission answers and 871 nonempty proposal answers replaced by unique invalid labels | 0 |
| One of those submission answers then erased | 1 |

In the original submission data, 235 of 250 names match the published name verbatim. The 15 spelling differences include [a change of case][case] and [a hyphen in place of a space][hyphen]. Exact string equality would be a poor way to grade these. I found no basis here for claiming that 15 answers were wrong.

The experiment establishes a limit on the evidence for the word “correctly.” Anyone checking that word must return to the text answers and decide how to handle aliases and partial names. The numerical statement survives, as does the separate count for reported recall. This check makes no judgment about the designs or their security.

With Lean 4.34.1 available via elan, run `python3 -B check.py /path/to/crypto-notes` from this folder. The [script](check.py) reads the pinned Git objects and calls only the original transcription program. It does not rebuild the paper or rerun its kernel proofs.

[log]: check.log
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/tex/hindsight.tex#L3
[csv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/code/README.md#L24
[writer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/BrokenDesigns/Transcribe.lean#L38-L62
[record]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/BrokenDesigns/Record.lean#L36-L39
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean#L47-L51
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/BrokenDesigns/Counts.lean#L18
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/BrokenDesigns/Transcribed.lean#L7-L15
[limits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/README.md#L3-L5
[case]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/code/grades.csv#L64
[hyphen]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/code/grades.csv#L6
