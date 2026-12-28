"""Assemble the pinned proofs used for the subgroup and basis theorems."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
folder = "notes/000213-additive-basis-conjecture-proof/lean"
done = set()


def emit(name):
    if name in done or name == "Mathlib":
        return
    rel = Path(folder, *name.split(".")).with_suffix(".lean")
    text = subprocess.check_output(["git", "-C", root, "show", f"{pin}:{rel}"]).decode()
    for dep in re.findall(r"^import (\S+)", text, re.M):
        emit(dep)
    body = re.sub(r"^import .*\n", "", text, flags=re.M)
    extra = len(re.findall("^noncomputable section$", body, re.M))
    print(f"\n-- {name}\nsection\n" + body + "\nend\n" * (1+extra))
    done.add(name)


print("import Mathlib")
emit("AdditiveBases.Conjecture")
assert len(done) == 8
