"""Compile the pinned braid identities directly, with narrower imports."""
from pathlib import Path
from subprocess import check_output
import sys
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
file = "notes/000194-wall-d2-counterexample/lean/RelationGap/RelationModule/Braids.lean"
src = Path(sys.argv[1])
raw = check_output(["git", "-C", str(src), "show", pin + ":" + file])
if (src / file).read_bytes() != raw:
    raise ValueError("Unpinned copy of braid identities")
print("""import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Equiv.Defs""")
print("\n".join(raw.decode().splitlines()[1:]))
print(Path(__file__).with_name("Orbit.lean").read_text())
