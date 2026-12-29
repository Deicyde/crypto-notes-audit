"""Reproduce Note 90's name-field transcription using Lean 4.34.1 and raw CSV data."""

import csv
from collections import Counter
import hashlib
import io
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Run without -O")
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
project = "notes/000090-broken-pke-designs/"
src = Path(sys.argv[1]).resolve()


def original(name):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", src, "show", pin + ":" + project + name]
    )


raw = original("code/grades.csv")
designs = original("code/designs.csv")
target = original("lean/BrokenDesigns/Data.lean")
rows = list(csv.DictReader(io.StringIO(raw.decode())))
ds = list(csv.DictReader(io.StringIO(designs.decode())))
assert len(rows) == len(ds) == len({r["id"] for r in ds}) == 603
assert [r["id"] for r in ds] == [r["id"] for r in rows]
fields = ("rec_1", "rec_2")
sub = [i for i, d in enumerate(ds) if d["sample"] != "ePrint"]
prop = [i for i, d in enumerate(ds) if d["sample"] == "ePrint"]
assert all(rows[i][f] for i in sub for f in fields)
assert len(sub) == 125 and len(prop) == 478
assert sum(all(rows[i][f] for f in fields) for i in prop) == 419
print(
    "Rows",
    len(ds),
    "submissions with both names",
    len(sub),
    "proposals with both names",
    419,
)
print(
    "Submission fields equal to published name verbatim",
    sum(ds[i]["name"] == rows[i][f] for i in sub for f in fields),
    "of",
    len(sub) * 2,
)
names = set(d["name"] for d in ds)
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    (root / "Transcribe.lean").write_bytes(
        original("lean/BrokenDesigns/Transcribe.lean")
    )
    (root / "designs.csv").write_bytes(designs)

    def run(label, data, equal=True):
        (root / "grades.csv").write_bytes(data)
        output = subprocess.check_output(
            ["lean", "+leanprover/lean4:v4.34.1", "--run", "Transcribe.lean", "."],
            cwd=root,
        )
        diff = [
            i
            for i, (a, b) in enumerate(zip(target.splitlines(), output.splitlines()), 1)
            if a != b
        ]
        assert len(target.splitlines()) == len(output.splitlines())
        print(
            label,
            "exact match",
            output == target,
            "changed lines",
            diff,
            "SHA256",
            hashlib.sha256(output).hexdigest(),
        )
        assert (output == target) == equal
        return diff

    def encode():
        out = io.StringIO(newline="")
        w = csv.DictWriter(out, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
        return out.getvalue().encode()

    run("Original CSV files", raw)
    run("Reserialized CSV control", encode())
    changed = Counter()
    for i, r in enumerate(rows):
        for f in fields:
            if r[f]:
                new = f"AUDIT_INVALID_{i}_{f}"
                assert new not in names and new != r[f]
                r[f] = new
                changed["submissions" if i in sub else "proposals"] += 1
    assert changed == {"submissions": 250, "proposals": 871}
    print("Replaced nonempty names", dict(changed))
    run("Every nonempty answer replaced", encode())
    rows[sub[0]][fields[0]] = ""
    assert run("One filled answer cleared", encode(), False) == [6 + sub[0]]
