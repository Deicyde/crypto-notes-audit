# Note 14 · Recounting the evidence table

The [standards summary](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/DOCUMENTS.md#L7-L23) combines several ways to count evidence. We matched the generated totals, then checked each against its description.

| Published figure | Recount | What changes |
|---|---|---|
| 15 of 71 second texts share at least a fifth of their lines with the first | **14** meet the exact threshold | The generator rounds one percentage up before it compares. |
| 42,204 lines of definitions, excluding lemmas and theorems | **150 explicit theorem declarations** span 601 of those lines | The counter measures whole files. |
| 34 top-ranked documents, supported by 1,462 theorems including lemmas | **29 records** belong to two documents outside that group | The two figures cover different sets of files. |

These are reporting findings. They do not establish an error in a proof or in the behavior of an implementation.

## A percentage rounds up

A [second text](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/second/README.md#L1-L5) is another transcription of a document. The authors [call a pair alike](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/DOCUMENTS.md#L148-L150) if at least one in five lines of the second text appears in the first. The generator [rounds the percentage](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/tools/table.py#L61-L66) before it [tests against 20](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/tools/table.py#L126-L128).

The [SP 800-186 row](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/DOCUMENTS.md#L198) gets the label *alike*. Using the authors’ exact rules for removing comments, normalizing text and ignoring short lines, 124 of 634 eligible lines match. That is **19.55836%**. It takes 127 matches to reach a fifth. The other 70 labels agree with an exact comparison.

The [recount](recount.py) checks each label against the original generator and changes only the final comparison to `5 * matches >= total`. It counts occurrences in the second text, as the original does. The label measures textual overlap. It cannot establish whether two authors or two transcriptions reasoned independently.

## The definition files contain proofs

The [display label](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/tools/table.py#L131-L133) excludes lemmas and theorems. The [calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/tools/table.py#L83-L87) counts every newline in each document’s main file and any `Requirements.lean` file. That gives exactly 42,204 across 88 main files and 28 requirements files. Separate proof files are excluded. Proofs that appear alongside definitions are still counted.

For example, the TLS file contains the [statement and proof of `length_transcript`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Rfc9846.lean#L362-L365). These four lines enter the total. We compiled the 116 files and their dependencies from scratch, 160 modules in all. [Lean identified the theorem declarations](Ranges.lean) and supplied their source locations. The [cross-check](check_lines.py) matched those locations to explicit theorem or lemma keywords in the counted files.

The [150 confirmed declarations](theorem_ranges.tsv) occupy **601 distinct lines in 50 files**, counted from the line containing the theorem name through the last line of the declaration, inclusive. The count excludes preceding documentation and generated declarations without an explicit theorem or lemma keyword. A span can contain comments or blank lines. Subtracting 601 would still leave imports, comments and other material. A precise label for the original figure is “lines in definition and requirement files.”

## Two totals have different scopes

The [generator](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/tools/table.py#L138-L142) counts the 34 documents in rank A, then separately counts every line in the three outside-comparison `claims.lock` files. The [ranking rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/DOCUMENTS.md#L21-L25) excludes comparisons that reach only underlying operations. Two documents with such comparisons account for 29 of the records.

| Where the recorded name appears | Records | Evidence |
|---|---:|---|
| Names for the 34 rank A documents | 1,383 | All 34 have at least one entry. |
| Addendum to SP 800-38A, rank B | 2 | [Document row](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/DOCUMENTS.md#L76), [records](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/references/verified-garbage/claims.lock#L856-L857), [scope of comparison](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/references/verified-garbage/Agree/Sp80038aAdd.lean#L1-L6) |
| RFC 8645, rank C | 27 | [Document row](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/DOCUMENTS.md#L116), [records](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/references/verified-garbage/claims.lock#L721-L747), [scope of comparison](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/references/verified-garbage/Agree/Rfc8645.lean#L1-L11) |
| Other names, including shared helpers | 50 | Examples include [bounds and common definitions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/references/verified-garbage/claims.lock#L1-L10). |
| **All three files** | **1,462** | [Recount output](recount.log) |

We grouped each name by the component after `Agree.` and compared it with the document identifiers. Neither of the two lower-ranked comparison modules is imported by another comparison module in that project. The authors disclose both limitations in the document rows. The issue arises in the summary, which places the full collection’s count next to the narrower group of 34.

A name alone does not say which proof depends on which helper. The 1,383 entries in rank A namespaces include supporting lemmas. They do not count 1,383 separate end-to-end guarantees. We recommend reporting the 34 documents and the full collection of 1,462 claim records separately.

## Reproduce

From this directory, set `src` to a clean [upstream checkout](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). The first check uses Python 3.10 or newer and imports the pinned table generator. The second also needs Elan and Lean 4.34.1. It builds the modules in a temporary directory and checks the exact declarations. The upstream checkout stays unchanged.

```sh
set -eu
src=/path/to/crypto-notes
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 recount.py "$src" > "$out/recount.log"
diff -u recount.log "$out/recount.log"
python3 check_lines.py "$src" > "$out/theorem_ranges.tsv"
diff -u theorem_ranges.tsv "$out/theorem_ranges.tsv"
```
