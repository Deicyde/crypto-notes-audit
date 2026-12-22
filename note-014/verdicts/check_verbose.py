#!/usr/bin/env python3
"""Run note 14's real reporter and table importer on two simulated outcomes."""
import contextlib
import io
import os
from pathlib import Path
import sys
import tempfile
from unittest.mock import patch

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(sys.argv[1]).resolve() / "notes/000014-standards/tools"))
original = os.getcwd()
import mutate
import table  # import changes cwd
os.chdir(original)

def synthetic_trial(doc, src, vectors, case, *prepared):
    if case[2:] == ("", ""):
        return "survived"  # unchanged control
    assert case in ((1, 2, "0", "1"), (3, 2, "0", "1"))
    return "time" if case[0] == 1 else "type"

def run(verbose):
    output = io.StringIO()
    env = {"JOBS": "1", "VERBOSE": "1" if verbose else ""}
    with patch.dict(os.environ, env, clear=True), \
         patch.multiple(mutate, ROOT=os.getcwd(), prepare=lambda *a: ([], []), attempt=synthetic_trial), \
         contextlib.redirect_stdout(output):
        try:
            mutate.main("Example")
        except SystemExit as exc:
            assert exc.code == 0, exc
    Path("report").write_text(output.getvalue())
    print("VERBOSE =", repr(env["VERBOSE"]))
    print(output.getvalue(), end="")
    table.take_changes(["report"])
    result = table.tsv("results/changes.tsv")[0]
    print("Imported type / explained:", result["type"], result["explained"])
    return int(result["type"]), int(result["explained"])

with tempfile.TemporaryDirectory() as tmp:
    try:
        os.chdir(tmp)
        Path("results").mkdir()
        Path("lean/Standards/Example").mkdir(parents=True)
        Path("lean/Standards/Example.lean").write_text("def x : Nat :=\n  0\ndef y : Nat :=\n  0\n")
        Path("lean/Standards/Example/survivors.tsv").write_text("0\t2:0\t1\tSynthetic reason\n")
        assert run(False) == (1, 1)
        assert run(True) == (0, 2)
    finally:
        os.chdir(original)
