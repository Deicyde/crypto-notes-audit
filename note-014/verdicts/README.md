# Note 14 · What a test verdict establishes

**Turning on detailed logging changed the final count in a two-case reproduction.** The raw results stayed the same. A separate test reached the `theorem` verdict even though an input timed out and a later failing input never ran.

Both examples use the pinned reporting code with **simulated outcomes**. The [published table](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/changes.tsv#L1-L125) has 765 cases classified as `theorem` and 1,365 as `explained`. We confirmed those sums. The examples establish how the program can classify results. The table alone cannot tell us which historical cases, if any, followed either path.

## Logging changes the final count

The [reporting script](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/tools/mutate.py#L222-L247) remembers a trial by source version, line number, column, old text and replacement. When looking up explanations, it uses the trimmed line text, column, old text and replacement within a document. The line number disappears. A document’s main file and its requirements file also share an explanation list.

The [test](check_verbose.py) puts the same number on two different lines in separate toy definitions. It simulates a timeout on the first edit and a compilation failure on the second. One explanation matches both lines. The real reporter and [table importer](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/tools/table.py#L46-L59) run twice in a temporary folder.

| Logging | Raw timeouts | Raw compile failures | Imported compile failures | Imported as explained |
|---|---:|---:|---:|---:|
| Default | 1 | 1 | 1 | 1 |
| `VERBOSE=1` | 1 | 1 | 0 | 2 |

The [two reports](check_verbose.log) have identical summary lines. By default, the [reporter prints individual records for selected outcomes](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/tools/mutate.py#L245-L258). With verbose logging it prints both records. The importer transfers each printed match to `explained`, including the compilation failure. Both runs exit successfully. This makes the final count depend on which details the log includes.

### How often do the identities repeat?

The [recount](count_explanations.py) generates the edit positions without running any trials. It matches the published number of edits for all 124 files and checks each row’s totals. The [observed counts](count_explanations.log) are as follows.

| Quantity at the pinned commit | Count |
|---|---:|
| Distinct edits including source position | 196,559 |
| Distinct keys used to match explanations | 182,750 |
| Explanation rows, all with distinct keys | 1,299 |
| Keys among those rows that match more than one position | 67 |
| Positions matching any explanation | 1,386 |
| Published cases marked explained | 1,365 |

Across 22 documents, the table counts 66 more explained cases than there are explanation rows. One explanation may legitimately cover several edits. The 21-position difference between all possible matches and published classifications does **not** establish 21 mistakes. To verify each decision, a reader would need the individual results and the records supplied to the importer.

## A proof failure can replace a timeout

The [method description](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/SOUNDNESS.md#L70-L84) says the first failed step determines the category. It describes `theorem` as a case where all test inputs pass and a proof fails because the change makes its statement false. The [runner’s own comment](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/tools/mutate.py#L2-L10) acknowledges that a proof can fail even if its statement remains true. It also says that after a timeout the remaining inputs run separately.

The [fallback loop](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/tools/mutate.py#L146-L164) stops after ten individual timeouts for one operation. If it has seen no explicit failure, it can return success without trying the next input. The [outer function](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/tools/mutate.py#L197-L220) remembers the timeout, then returns `theorem` instead if a proof build fails. The [documented test command](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/check.sh#L71-L75) enables that proof stage.

The [test](check_mutation_verdict.py) runs the actual decision logic and substitutes simulated test and build results. Each row below uses a single operation. The last input would fail if reached.

| Earlier timeouts | Last input reached? | Proof build | Raw verdict |
|---:|---|---|---|
| 9 | Yes | Skipped | `vectors` |
| 10 | No | Fails | `theorem` |
| 10 | No | Succeeds | `time` |

Even one timeout followed by a passing input yields `theorem` when the proof build fails. The [full output](check_mutation_verdict.log) includes both controls. These are raw verdicts. The later explanation review can reclassify them, and the published totals contain no per-case execution trace.

## How to make the results verifiable

Give each edit a stable identity that includes the file and source position. Store one result for every edit independently of log verbosity. Record timeouts, skipped inputs, proof build failures and any subsequent review separately. A claim that a changed statement is false needs evidence beyond a failed build.

[Run all checks](../README.md) · [Review the separate reading estimates](../readings/README.md)
