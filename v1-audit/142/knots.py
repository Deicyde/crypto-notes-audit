"""Reproduce the selected Note 142 declarations at the pinned revision."""
from pathlib import Path
from subprocess import check_output
import re
import sys

root = Path(sys.argv[1]).resolve()
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
sources = {
    "FourSphere": "notes/000142-four-sphere-recognition-undecidable/lean",
    "Shared": "notes/000017-index-of-encryption-and-complexity-notes/lean/shared",
}
done = set()


def read(name):
    path = Path(*name.split(".")).with_suffix(".lean")
    rel = Path(sources[name.split(".")[0]]) / path
    return check_output(["git", "-C", root, "show", f"{pin}:{rel}"]).decode()


def emit(name):
    if name in done or name == "Mathlib":
        return
    text = read(name)
    if name == "FourSphere.Groups.Basic":
        lines = text.splitlines()
        text = "\n".join(lines[:1] + lines[2:95] + lines[140:147] + lines[166:])
    if name == "FourSphere.KnotGroup":
        text = "\n".join(text.splitlines()[:28]) + "\nend FourSphere"
    for dep in re.findall(r"^import (\S+)", text, re.M):
        emit(dep)
    body = re.sub(r"^import .*\n", "", text, flags=re.M)
    sections = len(re.findall("^noncomputable section$", body, re.M))
    print(f"\n-- {name}\nsection\n" + body + "\nend\n" * (1+sections))
    done.add(name)


print("import Mathlib")
emit("FourSphere.Groups.Defs")
emit("FourSphere.Homotopy.Marking")
assert len(done) == 20
emit("FourSphere.KnotGroup")
assert len(done) == 37, len(done)
