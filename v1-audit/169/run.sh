#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 replay.py "$1" | lean +leanprover/lean4:v4.34.1 -j1 --stdin
