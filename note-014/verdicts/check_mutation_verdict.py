#!/usr/bin/env python3
"""Exercise note 14's actual verdict logic with simulated build and vector results.

Usage: python3 check_mutation_verdict.py /path/to/crypto-notes
Only the synthetic fixture is run. No Lean build or published test is rerun.
"""
from pathlib import Path
from unittest.mock import patch
import os
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(sys.argv[1]).resolve() / "notes/000014-standards/tools"))
import mutate


def probe(slow, last, proof_ok):
    seen = []
    proofs = []
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        (base / "lean-toolchain").touch()
        (base / "Standards").mkdir()
        (base / "Theorems").mkdir()
        (base / "Standards/Example.lean").write_text("def x := 0\n")
        (base / "Theorems/Example.lean").write_text("import Standards.Example\n")
        cases = base / "cases"
        cases.write_text("example slow\n" * slow + f"example {last}\n")

        def passes(folder, files, limit):
            for filename in files:
                for line in (Path(folder) / filename).read_text().splitlines():
                    outcome = line.split()[1]
                    seen.append(outcome)
                    if outcome == "slow":
                        raise mutate.Time("simulated timeout")
                    if outcome == "fail":
                        return False
            return True

        def lean(folder, mod, *args):
            assert mod == "Theorems/Example"
            proofs.append(mod)
            return proof_ok

        with patch.dict(os.environ, {"THEOREMS": "1", "LEAN_PATH": "", "PART": ""}), \
             patch.multiple(mutate, passes=passes, lean=lean,
                            elaborate=lambda *args: "ok", link=lambda *args: None,
                            source=lambda name: str(base / (name + ".lean"))):
            result = mutate.catch("Example", "def x := 0\n", [str(cases)],
                                  (0, 9, "0", "1"), tmp, [], [])
    return result, last in seen, bool(proofs)


print("timeouts final_case proof_would_pass verdict final_case_seen proof_attempted")
for args, expected in [
    ((0, "fail", False), ("vectors", True, False)),
    ((9, "fail", False), ("vectors", True, False)),
    ((10, "fail", False), ("theorem", False, True)),
    ((10, "fail", True), ("time", False, True)),
    ((1, "pass", False), ("theorem", True, True)),
    ((1, "pass", True), ("time", True, True)),
]:
    observed = probe(*args)
    print(*args, *observed)
    assert observed == expected, (observed, expected)
