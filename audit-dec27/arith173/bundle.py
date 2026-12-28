"""Bundle the pinned arithmetic dependency closure in topological order."""
from pathlib import Path
import subprocess, sys, re
root = Path(sys.argv[1]).resolve()
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
prefix = "notes/000173-frege-depth-hierarchy/lean/"
assert subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"],text=True).strip() == pin
imports, modules = set(), {}
def visit(name):
    if not name.startswith("DepthHierarchy."):
        imports.add(name)
        return
    if name in modules:
        return
    text = subprocess.check_output(["git","-C",root,"show",pin+":"+prefix+name.replace(".","/")+".lean"],text=True)
    lines = []
    for line in text.splitlines():
        if line.startswith("import "):
            visit(line.split()[1])
        else:
            lines.append(line)
    modules[name] = "\n".join(lines)
visit('DepthHierarchy.Arithmetic')
visit('DepthHierarchy.Numbering.Listing')
assert len(modules) == 42
assert not re.search(r"\b(?:sorry|sorryAx|admit|native_decide)\b|^\s*axiom ", "\n".join(modules.values()), re.M)
if sys.argv[2:] == ["--imports"]:
    print(*(i for i in sorted(imports) if i.startswith("Shared.")))
elif sys.argv[2:] == ["--info"]:
    print(len(modules), *sorted(imports))
    print(*modules,sep="\n")
else:
    print("\n".join("import "+mod for mod in sorted(imports)))
    for name, body in modules.items():
        print("\n-- "+name+"\nsection\n"+body+"\nend")
