"""Emit the pinned bodies needed for the monotone matching and clique bounds."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
sources = {
    "MonotoneMatching": "notes/000153-matching-monotone-exponential/lean",
    "Shared": "notes/000017-index-of-encryption-and-complexity-notes/lean/shared",
}
done = set()


def fetch(name):
    path = Path(*name.split(".")).with_suffix(".lean")
    rel = Path(sources[name.split(".")[0]]) / path
    return subprocess.check_output(["git", "-C", root, "show", f"{pin}:{rel}"]).decode()


def emit(name):
    if name in done or name == "Mathlib":
        return
    text = fetch(name)
    for dep in re.findall(r"^import (\S+)", text, re.M):
        emit(dep)
    body = re.sub(r"^import .*\n", "", text, flags=re.M)
    extra = len(re.findall("^noncomputable section$", body, re.M))
    # A notation inherits a doc string from a constructor with none.
    options = "set_option warningAsError false\n" if name == "Shared.Complexity.PolyTime.Machine.Stacks" else ""
    print(f"\n-- {name}\nsection\n" + options + body + "\nend\n" * (1+extra))
    done.add(name)


attribute = "MonotoneMatching.LogSpace.Attribute"
if len(sys.argv) == 3 and sys.argv[2] == "attribute":
    print(fetch(attribute), end="")
else:
    print("import Support")
    done.add(attribute)
    emit("MonotoneMatching.Consequences.Clique")
    assert len(done) == 101
