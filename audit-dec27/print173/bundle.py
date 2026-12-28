"""Use the earlier replay's pinned source traversal for the 38 upstream modules."""
from pathlib import Path
import re
import runpy
import sys

root = Path(sys.argv[1]).resolve()
base = Path(__file__).resolve().parent
source = runpy.run_path(str(base.parent.parent / "frege-depth" / "replay.py"))
assert source["PIN"] == "a9d52cd52f439085d5bcb306a8c318cd258878e9"
imports, modules = source["sources"](root)
if sys.argv[2:] == ["--imports"]:
    print(*(i for i in imports if i.startswith("Shared.")))
    raise SystemExit
assert not sys.argv[2:]
prelude = "\n".join("import " + mod for mod in imports)
body = "".join("\n-- " + mod + "\nsection\n" + text + "\nend\n" for mod, text in modules.items())
assert not re.search(r"\b(?:sorry|sorryAx|admit|native_decide)\b|^\s*axiom ", body, re.M)
sys.stdout.write(prelude + "\n" + body)
