"""Join the audit files in dependency order, closing their file-local sections."""
import re
from pathlib import Path

here = Path(__file__).resolve().parent
names = "Probe Steps Giant Dispatch Node Recursion Resources Solver Joint".split()
print("import Alg178\nimport Trials178")
seen = {"Choice178", "Run178", "Alg178", "Trials178"}
for name in names:
    lines = (here / (name + ".lean")).read_text().splitlines(keepends=True)
    while lines and lines[0].startswith("import "):
        dep = lines.pop(0).strip().split()[1]
        assert dep in seen, (name,dep)
    body = "".join(lines)
    assert not re.search(r"^\s*(?:import |#eval|set_option)|\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|implemented_by|partial\s+def)\b",body,re.M), name
    assert body.count('noncomputable section') == 1
    n = len(re.findall(r"^(?:(?:noncomputable )?section|namespace)\b",body,re.M))-len(re.findall(r"^end\b",body,re.M))
    assert n in (0,1), name
    print("\n-- " + name + ".lean\nsection\n" + body.rstrip() + "\n" + "end\n"*(n+1))
    seen.add(name)
