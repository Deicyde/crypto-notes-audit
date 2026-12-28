"""Assemble the local checks in dependency order without changing their bodies."""
import re
from pathlib import Path
here = Path(__file__).resolve().parent
names = "Core Correct Weights Time Results Seal Helpers Base UniqueVars UniqueClauses Actual Complete".split()
print("import TrimBundle")
seen = {"TrimBundle"}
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
