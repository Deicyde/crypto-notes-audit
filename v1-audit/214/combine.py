"""Combine the pinned sources imported by List123.Refined in dependency order."""
from pathlib import Path
import re
import subprocess
import sys

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
root = Path(sys.argv[1]).resolve()
sources = {
    "List123": "notes/000214-list-1-2-3-conjecture/lean",
    "Shared": "notes/000017-index-of-encryption-and-complexity-notes/lean/shared",
}
done = set()


def build(name):
    if name in done or name == "Mathlib":
        return
    path = Path(*name.split(".")).with_suffix(".lean")
    rel = Path(sources[name.split(".")[0]]) / path
    content = subprocess.check_output(["git", "-C", root, "show", f"{pin}:{rel}"])
    for dep in re.findall(r"^import (\S+)", content.decode(), re.M):
        build(dep)
    text = re.sub(r"^import .*\n", "", content.decode(), flags=re.M)
    extra = text.count("\nnoncomputable section") + int(text.startswith("noncomputable section"))
    print("\nsection\n" + text + "\nend\n" * (1 + extra))
    done.add(name)


print("import Mathlib")
build("List123.Refined")
