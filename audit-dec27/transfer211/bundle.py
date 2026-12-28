"""Repack verified source files into one Lean module to avoid repeated Mathlib loads."""
from pathlib import Path
import re
import sys

source, out = (Path(s) for s in sys.argv[1:])
notes = source / "notes"
roots = (notes / "000211-partition-rank-vs-analytic-rank/lean",
         notes / "000017-index-of-encryption-and-complexity-notes/lean/shared")
target = "PartitionRank.Halving.Construction"
prebuilt = {
    "Mathlib", "Shared.Probability.Basic", "Shared.Probability.Entropy.Definitions",
    "Shared.Probability.Bernoulli", "Shared.LinearAlgebra.Logb",
    "Shared.LinearAlgebra.Subspaces", "Shared.Algebra.Polynomial.Roots",
    "Shared.Algebra.MvPolynomial.Basic", "Shared.LinearAlgebra.Estimates",
}
modules = {}
seen = set()
imports = []

def visit(module):
    if module in seen:
        return
    seen.add(module)
    if module in prebuilt:
        imports.append(module)
        return
    relative = module.replace(".", "/") + ".lean"
    (path,) = (root / relative for root in roots if (root / relative).is_file())
    text = path.read_text()
    for line in text.splitlines():
        if line.startswith("import "):
            _, dependency = line.split()
            visit(dependency)
    opens = len(re.findall(r"^(?:noncomputable )?(?:section|namespace)\b", text, re.M))
    closes = len(re.findall(r"^end\b", text, re.M))
    if opens - closes not in (0, 1):
        raise ValueError("unexpected section count in " + module)
    body = re.sub(r"^import [^\n]*\n", "", text, flags=re.M)
    modules[module] = f"\n-- {module}\nsection\n" + body + "\nend\n" * (1 + opens - closes)

visit(target)
if len(modules) != 22 or prebuilt != set(imports):
    raise ValueError("unexpected dependency closure")
text = "".join("import " + m + "\n" for m in imports) + "".join(modules.values())
if re.search(r"\b(?:axiom|unsafe|sorry|native_decide|admit|extern|implemented_by|sorryAx)\b", text):
    raise ValueError("unexpected proof or declaration in source bundle")
dest = out / (target.replace(".", "/") + ".lean")
dest.parent.mkdir(parents=True, exist_ok=True)
dest.write_text(text)
