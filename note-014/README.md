# Note 14 · Evidence and reproduction

- [Evidence table recount](metrics/README.md) covers the overlap threshold, declaration lines and outside-comparison records. It includes [a clean Lean rebuild](metrics/README.md#reproduce).
- [Clause overlap and omission estimates](readings/README.md) checks the reported counts for 88 documents and compares the 400-row historical sample with the revised tables.
- [Test verdicts and explanation counts](verdicts/README.md) checks all 124 rows of the changes table. Two synthetic examples isolate the effect of logging and timeouts on classification.

For the five reading and verdict checks below, use Python 3.10 or newer with assertions enabled and a local checkout of [the audited revision](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). From the audit repository root, run the following shell commands. Adjust `src` to point to the upstream checkout.

```sh
set -eu
src=../source
test "$(git -C "$src" rev-parse HEAD)" = a9d52cd52f439085d5bcb306a8c318cd258878e9
out=$(mktemp)
trap 'rm -f "$out"' EXIT
for check in readings/reading_counts readings/historical_sample \
             verdicts/count_explanations verdicts/check_verbose verdicts/check_mutation_verdict
do
    case "$check" in
        readings/*) input="$src/notes/000014-standards" ;;
        verdicts/*) input="$src" ;;
    esac
    python3 "note-014/$check.py" "$input" > "$out"
    diff -u "note-014/$check.log" "$out"
done
```

A successful run produces no differences. The scripts use the Python standard library and the upstream reporting tools. These five checks need no Lean build. They do not rerun the original review or the original test trials.
