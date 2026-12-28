"""Use the pinned definitions verbatim and append the independent proofs."""
from pathlib import Path
from subprocess import check_output
import sys

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
path = "notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Decidable/"
src = Path(sys.argv[1])

def emit(file, start, stop):
    name = file if file.endswith(".lean") else path + file + ".lean"
    data = check_output(["git", "-C", str(src), "show", pin + ":" + name])
    if (src / name).read_bytes() != data:
        raise ValueError(name)
    print("\n".join(data.decode().splitlines()[start-1:stop]))

print("""import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Abel
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.GroupTheory.Commutator.Basic""")
emit("notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Groups/PresentationDefs.lean", 11, 12)
print("""namespace SubgroupMembership
open scoped commutatorElement
variable {V Q : Type}
open FreeGroup (of) in""")
emit(path.removesuffix("Decidable/") + "Definitions.lean", 65, 65)
print("namespace ArtinGroup")
emit(path.removesuffix("Decidable/") + "Background/ArtinGroups.lean", 22, 27)
print("""end ArtinGroup
namespace Chordal
noncomputable section
open Classical""")
emit("Lattices", 18, 18)
emit("Extension", 77, 79)
emit("Saturation", 20, 31)
emit("Chordal", 29, 43)
print(Path(__file__).with_name("Short.lean").read_text())
