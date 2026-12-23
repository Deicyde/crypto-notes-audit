#!/bin/sh
set -eu
if [ "$#" -ne 1 ]; then
  echo "Usage: sh reproduce.sh /path/to/crypto-notes" >&2
  exit 2
fi
src=$(cd "$1" && pwd)
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS.txt
else
  LC_ALL=C shasum -a 256 -c SHA256SUMS.txt
fi
for job in imports preflight; do
  python3 -B "trace/$job.py" "$src" > "$out/$job.log"
  diff -u "trace/$job.log" "$out/$job.log"
done
python3 -B trace/registry.py "$src" > "$out/Registry.md"
diff -u trace/Registry.md "$out/Registry.md"
python3 -B compose/specialize.py "$src" > "$out/Specialize.lean"
diff -u compose/Specialize.lean "$out/Specialize.lean"
(cd "$out" && lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Specialize.lean > Specialize.log)
diff -u compose/Specialize.log "$out/Specialize.log"
echo "Imports, source filters, theorem map and abstract specialization matched."
python3 -B run_fixture.py "$src" --save "$out/transcripts" > "$out/checker.log"
diff -u checker.log "$out/checker.log"
echo "All three checker outcomes matched, including the expected coverage failure."
