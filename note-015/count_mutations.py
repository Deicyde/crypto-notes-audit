"""Recount the mutation and control lists in note 15, without running its tests.

Usage: python3 count_mutations.py path/to/notes/000015-processor-model
The pin is a9d52cd52f439085d5bcb306a8c318cd258878e9. No repository files are changed.
"""
from collections import Counter, defaultdict
from pathlib import Path
import re
import sys

note = Path(sys.argv[1])

def lines(name):
    return (note / name).read_text(encoding="utf-8").splitlines()

# The processor comparison suite. Reconstruct what seeded.py writes in memory,
# because two different search-and-replace expressions can make the same file.
edits = defaultdict(list)
checks = set()
expected = []
for i, line in enumerate(lines("test/seeds.txt"), 1):
    if line.startswith("#"):
        continue
    suite, name, label, before, after = line.replace(r"\n", "\n").split("\t")
    original = (note / "lean/Isa" / (name + ".lean")).read_text(encoding="utf-8")
    assert original.count(before) == 1
    changed = original.replace(before, after)
    assert changed != original
    edits[name, changed].append((i, suite, label))
    checks.add((name, changed, suite))
    replacement = after.splitlines()[0] if after.strip() else "without " + before.strip()
    expected.append(f"{suite} {name} {label}: {replacement}")
seen = [re.sub(r"^seen(?: \(V[12]\))?: ", "", l)
        for l in lines("results/mutants.txt") if l.startswith("seen")]
assert Counter(expected) == Counter(seen)
print(f"Seeded tests: {len(seen)} rows seen, {len(checks)} distinct (file result, suite) pairs, "
      f"{len(edits)} distinct changed files including their paths.")
for rows in edits.values():
    if len(rows) > 1:
        print("  Same file result at seeds.txt rows", *rows)
assert (len(seen), len(checks), len(edits)) == (360, 359, 358)

# Sail's suite is separate. Count source edit instructions (module, original
# fragment, replacement). Reusing an edit with another proof target is useful.
sail = defaultdict(list)
attempts = Counter()
targeted = set()
for arch in ("x86", "arm"):
    recorded = iter(enumerate(lines(f"results/sail-mutants-{arch}.txt"), 1))
    for i, line in enumerate(lines(f"lean/sail/mutants-{arch}.txt"), 1):
        if line.startswith("["):
            lib, module = line[1:-1].split()
            continue
        target, old, new = re.fullmatch(r"(\w+)  (.*) ⟹ ?(.*)", line).groups()
        n, result = next(recorded)
        status, _, descr = result.split(" ", 2)
        assert descr.strip() == f"{lib} {old} ⟹ {new}".strip()
        edit = (module, old.replace(r"\n", "\n"), new.replace(r"\n", "\n"))
        sail[edit].append((arch, i, f"{lib}.{target}", n, status))
        attempts[status] += 1
        targeted.add((edit, lib, target))
    assert next(recorded, None) is None
assert all(len({row[-1] for row in rows}) == 1 for rows in sail.values())
outcomes = Counter(rows[0][-1] for rows in sail.values())
print(f"Sail: {sum(attempts.values())} rows {dict(attempts)}, "
      f"{len(targeted)} distinct (edit, proof target) pairs, {len(sail)} distinct edit instructions {dict(outcomes)}.")
for rows in sail.values():
    if len(rows) > 1:
        print("  Same edit instruction at (architecture, row, target, result row, status)", *rows)
assert (sum(attempts.values()), len(targeted), len(sail)) == (380, 379, 371)
assert attempts == {"refused": 364, "limit": 16} and outcomes == {"refused": 355, "limit": 16}
