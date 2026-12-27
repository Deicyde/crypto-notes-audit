"""Note 174. Check the local import closure and the sampling convention."""
import os
import re
import subprocess
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
root = Path(os.environ["SOURCE_ROOT"]).resolve()
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
roots = {"DenseCNF": "notes/000174-random-3cnf-hard-for-res-parity/lean",
         "Shared": "notes/000017-index-of-encryption-and-complexity-notes/lean/shared"}


def git(*args):
    return subprocess.check_output(["git", "-C", str(root), *args]).decode()


assert git("rev-parse", "HEAD").strip() == pin
seen = {}
pending = {"DenseCNF.Random"}
while pending:
    module = min(pending)
    pending.remove(module)
    if module in seen:
        continue
    path = roots[module.split(".")[0]] + "/" + module.replace(".", "/") + ".lean"
    source = git("show", pin + ":" + path)
    seen[module] = source
    for line in source.splitlines():
        if re.match(r"^\s*(?:(?:public|meta)\s+)*import\s+", line):
            match = re.fullmatch(r"\s*(?:(?:public|meta)\s+)*import\s+([\w.]+)\s*(?:--.*)?", line)
            assert match, line
            name = match[1]
            head = name.split(".")[0]
            assert head in roots or head == "Mathlib", name
            if head in roots:
                pending.add(name)
local = sorted(m for m in seen if m.startswith("DenseCNF."))
assert "DenseCNF.Statements" in local and "DenseCNF.Expansion" in local
assert not any(m.startswith("DenseCNF.ProofSearch") for m in local)
assert "theorem random_formulas : RandomFormulas" in seen["DenseCNF.Random"]
assert "def ProofSearch : Prop" in seen["DenseCNF.Statements"]
print("Source:", pin)
print("Local import closure from DenseCNF.Random, excluding Mathlib:", len(seen))
print("Note modules:", ", ".join(local))
print("ProofSearch statement present. ProofSearch proof modules absent.")

# For n = k = 3 each signed clause forbids a unique assignment.
truth = list(product((False, True), repeat=3))
outcomes = Counter()
for order in permutations(range(3)):
    for signs in truth:
        literals = list(zip(order, signs))
        bad = [i for i,x in enumerate(truth) if all(x[v] != b for v,b in literals)]
        assert len(bad) == 1
        outcomes[bad[0]] += 1
assert outcomes == Counter({j: factorial(3) for j in range(8)})
# Dynamic program over the sets of assignments excluded by the first j clauses.
counts = Counter({0: 1})
for _ in range(8):
    updated = Counter()
    for mask, ways in counts.items():
        for bit, weight in outcomes.items():
            updated[mask | (1 << bit)] += ways * weight
    counts = updated
total = sum(counts.values())
assert total == 48**8
failure_of_sat = Fraction(counts[255],total)
assert failure_of_sat == Fraction(factorial(8),8**8) == Fraction(315,131072)
print("Eight independent draws, all 48 ordered clauses equally likely.")
print("Unsatisfiable outcomes:",counts[255],"of",total)
print("Unsatisfiable probability:",failure_of_sat)
print("Selecting all eight distinct unordered clauses instead: 1")
