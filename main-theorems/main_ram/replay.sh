#!/bin/bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
src="${1:-$here/../source}/notes/000165-ram-nondeterministic-linear-time/lean"
tmp="$(mktemp -d "${TMPDIR:-/tmp}/note165-inmemory.XXXXXXXX")"
trap 'rm -rf "$tmp"' EXIT
cd "$src"
{
  cat "$here/Prefix.lean.in"
  sed -n '25,31p' RamLinearTime/Definitions.lean
  cat "$here/Middle.lean.in"
  sed -n '10,97p' RamLinearTime/Definitions/InMemory.lean
  cat "$here/Proof.lean.in"
  sed -n '61,64p' RamLinearTime/Statements.lean
  cat "$here/Checks.lean.in"
} > "$tmp/VerifierCheck.lean"
cmp "$tmp/VerifierCheck.lean" "$here/VerifierCheck.lean"
lean -j1 -DautoImplicit=false "$tmp/VerifierCheck.lean"
