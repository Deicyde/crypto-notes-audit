#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
unset PYTHONOPTIMIZE
start="$PWD"
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/clauses.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
python3 -B - <<'PY'
from hashlib import sha256
from pathlib import Path
for line in Path("SHA256SUMS.txt").read_text().splitlines():
    h, f = line.split("  ", 1)
    if sha256(Path(f).read_bytes()).hexdigest()!=h:
        raise SystemExit("Checksum mismatch in "+f)
print("Package checksums OK")
PY
if [[ $# -gt 0 ]]; then
  case "$1" in
    /*) tree=$1 ;;
    *) tree="$start/$1" ;;
  esac
else
  tree="$out/source"
fi
python3 -B - "$tree" "$#" <<'CHECK'
import sys,subprocess
from pathlib import Path
from hashlib import sha256
pin='a9d52cd52f439085d5bcb306a8c318cd258878e9'
files={'notes/000171-random-cnf-bounded-depth-frege/lean/lean-toolchain': 'd5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b',
       'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CNF.lean': 'efedbc8d02826754aad4c857e921445c8811b816783f4887804c4e68365c1c9d',
       'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Derivation.lean': '7fd706edd341ce9d593632636a970caeb696d0b4215fcb3a31ca851a3d2c9b36',
       'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege.lean': 'e7ce23050e527ef36db2927d1a98b650d76da7207ba82c01a69651af75027282',
       'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/FregeDepth.lean': '4faf816e6622596a8c0c524635206fc51a482754aaf565297fda8a8871516dbf'}
for path,digest in files.items():
    target=Path(sys.argv[1])/path
    if sys.argv[2]=='0':
        target.parent.mkdir(parents=True,exist_ok=True)
        subprocess.run(['curl','-q','--proto','=https','-fsSL','--retry','3','--max-time','75',
                        'https://raw.githubusercontent.com/anthropics/crypto-notes/'+pin+'/'+path,
                        '-o',str(target)],check=True)
    if sha256(target.read_bytes()).hexdigest()!=digest:
        raise SystemExit('Upstream checksum mismatch in '+path)
print('Verified five upstream files')
CHECK
deps="$tree/notes/000017-index-of-encryption-and-complexity-notes/lean/shared"
toolchain=$(cat "$tree/notes/000171-random-cnf-bounded-depth-frege/lean/lean-toolchain")
mkdir -p "$out/Shared/ProofSystems"
export LEAN_PATH="$out"
for f in CNF Derivation Frege FregeDepth; do
  lean "+$toolchain" --root="$deps" -o "$out/Shared/ProofSystems/$f.olean" "$deps/Shared/ProofSystems/$f.lean"
done
lean "+$toolchain" Invariance.lean > "$out/Invariance.log"
lean "+$toolchain" -DautoImplicit=false Repetitions.lean > "$out/Repetitions.log"
for name in orders duplication; do
  python3 -B "$name.py" > "$out/$name.log"
done
for name in Invariance Repetitions orders duplication; do
  diff -u "$name.log" "$out/$name.log"
  echo "$name OK"
done
