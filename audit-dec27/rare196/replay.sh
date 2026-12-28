#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
source=$(CDPATH='' cd -- "${1:?Pass the pinned upstream checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$source" rev-parse HEAD)" = "$pin"
git -C "$source" diff --quiet "$pin" -- notes/000196-symmetric-group-diameter/lean \
  notes/000196-symmetric-group-diameter/tex/intro.tex notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run under lake env with the pinned GroupDiameter.Sign module built}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
cp "$here/Rare.lean" "$out/"
test "$(grep '^import ' "$out/Rare.lean")" = 'import GroupDiameter.Sign'
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial)([^[:alnum:]_]|$)' "$out/Rare.lean"; then exit 1; fi
python3 -I -B - "$source" "$out/Rare.lean" <<'PY'
from pathlib import Path
import sys

base = Path(sys.argv[1]) / "notes/000196-symmetric-group-diameter/lean/GroupDiameter"
a = Path(sys.argv[2]).read_text()
t = (base / "Third.lean").read_text().splitlines()
s = (base / "Statements.lean").read_text().splitlines()
def require(text):
    if a.count(text) != 1:
        raise SystemExit("Mismatch with pinned source for " + text)
require("\n".join(t[13:25]))
require("\n".join(s[84:95]))
require("def FinalAt (r : ℕ) (C : ℝ) : Prop :=\n  " +
        s[87].split("∃ C : ℝ, ")[1] + "\n" + s[88])
start = "theorem exists_doublings {t : ℕ} (h : PastThreshold n t) : "
if not (t[28].startswith(start) and t[29].endswith(" := by") and
        t[11] == "variable {n t : ℕ}"):
    raise SystemExit("Unexpected integer doubling lemma signature")
require("def Doublings : Prop :=\n  ∀ {n t : ℕ}, PastThreshold n t → " +
        t[28][len(start):] + "\n" + t[29][:-6])
PY
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DwarningAsError=true -Dpp.fullNames=true -R "$out" -o "$out/Rare.olean" \
  "$out/Rare.lean" >"$out/run.log" 2>&1; then cat "$out/run.log"; exit 1; fi
if grep -Ev "^'GroupDiameter\.Rare196\.[[:alnum:]_]+' depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]$" "$out/run.log"; then exit 1; fi
test "$(grep -c 'depends on axioms:' "$out/run.log")" -eq 26
diff -u "$here/expected.log" "$out/run.log"
cat "$out/run.log"
python3 -I -B "$here/chain.py" >"$out/chain.log"
diff -u "$here/chain.log" "$out/chain.log"
