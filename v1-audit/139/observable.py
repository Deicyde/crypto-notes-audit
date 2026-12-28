"""Emit the pinned bodies needed for the quantum circuit simulation."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
sources = {
    "Superlinear": "notes/000139-p-needs-superlinear-circuits/lean",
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
    print(f"\n-- {name}\nsection\n" + body + "\nend\n" * (1+extra))
    done.add(name)


if len(sys.argv) == 3 and sys.argv[2] == 'support':
    print("import Mathlib")
    emit("Shared.LinearAlgebra.Positivity")
    emit("Superlinear.Gates.Tactic")
    assert len(done) == 3
else:
    print("import Support")
    done.update(("Shared.LinearAlgebra.Positivity", "Shared.Complexity.Definitions.Bits", "Superlinear.Gates.Tactic"))
    emit("Superlinear.Quantum.ToSignedSum")
    assert len(done) == 61
