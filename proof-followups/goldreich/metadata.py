"""Read Note 18's project registration and import headers. No Lean code executes."""
from collections import Counter
from pathlib import Path
import json
import re
import sys
import subprocess

if not __debug__:
    raise RuntimeError("Run without Python optimization.")
root = Path(sys.argv[1]).resolve()
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"


def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(root), *args]).decode().strip()


assert git("rev-parse", "HEAD") == pin, "Check out the pinned commit first"
assert not git("status", "--porcelain", "--untracked-files=no", "--",
               "notes/000017-index-of-encryption-and-complexity-notes",
               "notes/000018-pke-from-three-xors"), "Use a clean checkout"
print("Upstream", pin)
index = root / "notes/000017-index-of-encryption-and-complexity-notes"
base = index / "lean"
folders = json.loads((base / "projects.json").read_text())
name = "pke-from-three-xors"
paper = (base / folders[name]).resolve()
assert paper == root / "notes/000018-pke-from-three-xors/lean"
assert (paper / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.34.1"
deps = json.loads((index / "lake-manifest.json").read_text())
rev = next(p["rev"] for p in deps["packages"] if p["name"] == "mathlib")
assert rev == "d13f23b723b8a846827a245b89c10fc7d3f11612"
print("Lean 4.34.1, Mathlib", rev)
project = json.loads((paper / "project.json").read_text())
groups = project["checks"]
named = []
steps = []
for label, group in groups.items():
    ts, ss = group["theorems"], group["steps"]
    named.extend(ts)
    steps.extend(ss)
    print(f"{label}: {len(ts)} named theorems, {len(ss)} listed steps")
assert len(named) == len(set(named)) == 22
assert len(steps) == 134 and set(named).isdisjoint(steps)
assert groups["main"]["theorems"][0] == "ThreeXors.Paper.main_theorem"
assert "ThreeXors.main_theorem" in groups["main"]["steps"]

# Read declaration headers only. This distinguishes the two same-suffix
# names without inferring a theorem's namespace from its filename.
for namespace, module, theorem, statement in [
    ("ThreeXors.Paper", "Paper/Main", "main_theorem", "MainTheorem"),
    ("ThreeXors.Paper", "Paper/Main", "for_any_predicate", "ForAnyPredicate"),
    ("ThreeXors.Paper", "Paper/Main", "theorems_in_full", "TheoremsInFull"),
    ("ThreeXors.Paper", "Paper/QuantumMain", "quantum_theorem", "QuantumTheorem"),
    ("ThreeXors.Paper", "Paper/QuantumMain", "quantum_theorems_in_full", "QuantumTheoremsInFull"),
    ("ThreeXors", "MainTheorem", "main_theorem", "MainTheorem"),
]:
    path = paper / "ThreeXors" / (module + ".lean")
    lines = path.read_text().splitlines()
    hits = [i for i, line in enumerate(lines)
            if re.match(rf"^theorem {theorem} : {statement}\b", line)]
    assert len(hits) == 1
    i = hits[0]
    assert [s for s in lines[:i] if s.startswith("namespace ")] == ["namespace " + namespace]
    assert not any(s.startswith("end ") for s in lines[:i])
    full = namespace + "." + theorem
    assert full in named or full in steps
    print(f"{path.relative_to(paper)}:{i+1} {full} -> {statement}",
          "(named)" if full in named else "(listed step)")

# Check local import closure for the two introductory statement files.
# The pinned files use ordinary one-module-per-line imports. Only follow
# ThreeXors and Shared. Report external roots, excluding them from totals.
def closure(starts):
    seen = set()
    pending = list(starts)
    outside = set()
    while pending:
        mod = pending.pop()
        if mod in seen:
            continue
        head = mod.split(".")[0]
        if head not in ("ThreeXors", "Shared"):
            outside.add(mod)
            continue
        where = paper if head == "ThreeXors" else base / "shared"
        file = where.joinpath(*mod.split(".")).with_suffix(".lean")
        lines = file.read_text().splitlines()
        for line in lines:
            if re.match(r"^\s*(?:(?:private|public|meta)\s+)*import\b", line):
                match = re.fullmatch(r"import ([\w.]+)(?:\s*--.*)?", line.rstrip())
                assert match, (file.name, line)
                pending.append(match.group(1))
        seen.add(mod)
    counts = Counter(m.partition(".")[0] for m in seen)
    return counts, sorted(outside), seen

for label, starts in (("headline", ["ThreeXors.Paper.Statements"]),
                      ("main statement group", groups["main"]["statements"]),
                      ("quantum statement group", groups["quantum"]["statements"])):
    counts, outside, seen = closure(starts)
    print(f"{label}: {counts['ThreeXors']} local files, {counts['Shared']} shared files, external imports", outside)
    if label == "headline":
        n = sum(len(paper.joinpath(*m.split(".")).with_suffix(".lean").read_text().splitlines())
                for m in seen if m.startswith("ThreeXors."))
        assert n == 84 and counts["Shared"] == 14
        print("Headline statement files in Note 18:", n, "source lines")

# Check import paths only, leaving all external packages opaque.
targets = ["ThreeXors.Paper.General.Statements", "ThreeXors.Paper.General.Main"]
for start in ["ThreeXors.Paper.Main", "ThreeXors.Paper.General.Main"]:
    counts, outside, seen = closure([start])
    general = [m for m in seen if m.startswith("ThreeXors.Paper.General.")]
    print(start, "local ThreeXors imports including self:", counts["ThreeXors"],
          "of which Paper.General:", len(general))
    if start == "ThreeXors.Paper.Main":
        assert "ThreeXors.InFull" in seen and not general
    else:
        assert all(m in seen for m in targets)
    print("Unexpanded module roots:", ", ".join(sorted({m.partition(".")[0] for m in outside})))
print("Source metadata only. No kernel replay or dependency audit was performed.")
