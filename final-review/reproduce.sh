#!/bin/sh
# Repeat the closeout checks. The full Note 18 replay is a separate job.
set -eu
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
src=$(cd "${1:?Pass the path of a clean crypto-notes checkout}" && pwd)
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
test "$(git -C "$src" rev-parse HEAD)" = a9d52cd52f439085d5bcb306a8c318cd258878e9
git -C "$src" diff --quiet HEAD -- notes/000014-standards notes/000015-processor-model
cd "$tmp"
python3 "$root/final-review/check.py" "$src" > coverage.log
diff -u "$root/final-review/coverage.log" coverage.log
echo "Source and register checks matched."
for test_name in reading_counts historical_sample; do
    python3 "$root/note-014/readings/$test_name.py" "$src/notes/000014-standards" > "$test_name.log"
    diff -u "$root/note-014/readings/$test_name.log" "$test_name.log"
    echo "Standards: $test_name matched."
done
for test_name in form_counts count_mutations prefix_coverage bytes_check tally; do
    python3 "$root/note-015/$test_name.py" "$src/notes/000015-processor-model" > "$test_name.log"
    diff -u "$root/note-015/logs/$test_name.log" "$test_name.log"
    echo "Processor: $test_name matched."
done
python3 - "$root/note-015/logs/processor-counts.csv" <<'PY'
from pathlib import Path
import sys
if Path(sys.argv[1]).read_text() != Path('processor-counts.csv').read_text():
    sys.exit('Processor CSV differs after newline normalization.')
print('Processor CSV matched after newline normalization.')
PY
for test_name in witness indices growth; do
    python3 "$root/v1-audit/173/$test_name.py" > "$test_name.log"
    diff -u "$root/v1-audit/173/$test_name.log" "$test_name.log"
    echo "Note 173: $test_name matched."
done
python3 "$root/final-review/check_replay.py" "$root/final-review/note18.log" > replay.log
diff -u "$root/final-review/replay-summary.log" replay.log
python3 "$root/final-review/test_replay.py" > test.log 2>&1 || { cat test.log; exit 1; }
echo "Note 18: the saved checker transcript matched. All 12 altered copies were rejected."
