"""Use the pinned definitions of the proof system, including its list convention."""
from pathlib import Path
import subprocess
import sys

src = Path(sys.argv[1])
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
base = "notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/"
print("import Mathlib.Combinatorics.Hall.Finite")
print("import Mathlib.Data.Finset.Max")
print("import Mathlib.Data.Finset.Card")
for name in ("CNF", "Derivation", "ParityResolution"):
    rel = base + name + ".lean"
    raw = subprocess.check_output(["git", "-C", str(src), "show", pin + ":" + rel])
    if raw != (src / rel).read_bytes():
        raise ValueError("Different source checkout")
    print("namespace ProofSystems" + raw.decode().split("namespace ProofSystems", 1)[1])
print(Path(__file__).with_name("Support.lean").read_text())
