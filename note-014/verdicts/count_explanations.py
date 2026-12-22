#!/usr/bin/env python3
"""Count only the identities used by the note 14 reporting script. No trials run."""
import sys
import csv
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True
root = Path(sys.argv[1]).resolve() / "notes/000014-standards"
sys.path.insert(0, str(root / "tools"))
import mutate

spec = root / "lean/Standards"
rows = list(csv.DictReader((root / "results/changes.tsv").open(), delimiter="\t"))
keys = Counter()
explain = Counter()
made, explained = Counter(), Counter()
perdoc = Counter()
for path in spec.glob("*/survivors.tsv"):
    for row in path.read_text().splitlines():
        key = (path.parent.name, *row.split("\t")[:3])
        explain[key] += 1
        perdoc[key[0]] += 1
for row in rows:
    doc = row["document"]
    name = doc.removesuffix("Requirements")
    path = spec / (name + ("/Requirements.lean" if name != doc else ".lean"))
    src = path.read_text()
    lines = src.split("\n")
    cases = {m for m in mutate.mutants(src) if m[2] != m[3]}
    assert len(cases) == int(row["made"]), doc
    for n, col, old, new in cases:
        key = (name, lines[n].strip(), f"{col}:{old}", new)
        keys[key] += 1
    made[doc] = len(cases)
    explained[name] += int(row["explained"])
print("Source files", len(rows), "case positions", sum(made.values()), "unique reporting keys", len(keys))
print("Explained", sum(explained.values()), "explanation rows", sum(explain.values()), "distinct explanation keys", len(explain))
print("Distinct explanation keys by number of matching case positions", sorted(Counter(keys[x] for x in explain).items()))
print("Positions with a matching explanation key", sum(keys[x] for x in explain))
print("Documents with more explained cases than rows", len(explained - perdoc), "excess", sum((explained - perdoc).values()))
print("Documents with more rows than explained cases", len(perdoc - explained), "excess", sum((perdoc - explained).values()))

assert len(rows) == 124 and sum(made.values()) == 196559 and len(keys) == 182750
assert sum(explained.values()) == 1365 and len(explain) == sum(explain.values()) == 1299
assert Counter(keys[x] for x in explain) == {1: 1232, 2: 57, 3: 3, 4: 4, 5: 3}
assert sum(keys[x] for x in explain) == 1386
assert len(explained - perdoc) == 22 and sum((explained - perdoc).values()) == 66
assert not perdoc - explained
assert sum(int(row["theorem"]) for row in rows) == 765
assert all(int(r["made"]) == sum(int(r[k]) for k in
           ("type", "bound", "vectors", "theorem", "explained", "open")) for r in rows)
