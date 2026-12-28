"""Assemble the local checks in dependency order without changing their bodies."""
import re
from pathlib import Path
here = Path(__file__).resolve().parent
names = "Guard Family Occurs Hidden Upper Encode Identical Answers Strict Different Budgets Pair".split()
print("import ArithmeticComparison")
seen = {"TrimArith", "Arith173"} | set("Codes Order Names Lift Transport Padding Zero Fixed Sizes Estimate Growth BaseCount Space Surj Recurrence Join Exact Witness LiteralInput Conclusion".split())
for name in names:
    raw = (here / (name + ".lean")).read_text()
    lines = raw.splitlines(keepends=True)
    while lines and lines[0].startswith("import "):
        dep = lines.pop(0).strip().split()[1]
        assert dep in seen, (name, dep)
    body = "".join(lines)
    assert not re.search(r"^\s*(?:import |#eval|set_option)|\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|implemented_by|partial)\b", body, re.M), name
    print("\n-- " + name + ".lean\nsection\n" + body.rstrip() + "\nend")
    seen.add(name)
