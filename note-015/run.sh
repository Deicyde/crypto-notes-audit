#!/bin/sh
# Run from any location. The source checkout must include the upstream tools directory.
set -eu
if [ "$#" -ne 1 ]; then echo "Usage: sh run.sh PATH_TO_CRYPTO_NOTES" >&2; exit 2; fi
src=$(cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
if [ "$(git -C "$src" rev-parse HEAD)" != "$pin" ]; then echo "Expected upstream commit $pin" >&2; exit 1; fi
note="$src/notes/000015-processor-model"
out=$(mktemp -d)
echo "Checks and temporary Lean build in $out"
cd "$out"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
for step in form_counts count_mutations prefix_coverage bytes_check tally; do
    python3 "$here/$step.py" "$note" > "$step.log"
    cat "$step.log"
done
python3 "$here/build.py" "$note" > build.log
cat build.log
for step in replay control_parser decoder_counts; do
    python3 "$here/$step.py" "$note" "$out/lean-comparator" > "$step.log"
    cat "$step.log"
done
(cd lean-comparator && LEAN_PATH="$PWD/.lake/build/lib/lean" lean -j1 -DautoImplicit=false "$here/ParseCheck.lean") > kernel.log
cat kernel.log
echo "Checks passed. Outputs retained in $out"
