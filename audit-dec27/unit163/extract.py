"""Assemble the audit with unmodified declarations read from the pinned commit."""
from pathlib import Path
from subprocess import check_output
from sys import argv

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
lib = "notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/"
base = "notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/"
def include(name, start=1, end=None):
    source = check_output(["git", "-C", argv[1], "show", pin + ":" + name + ".lean"]).decode()
    print("\n".join(source.splitlines()[start - 1:end]), end="\n\n")

print("""import Std
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Support
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bits
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Order.Floor.Div
""")
root = Path(__file__).resolve().parent
print((root / "Unit.lean").read_text().removeprefix("import Std\n"))
include(lib + "Complexity/Definitions/WordRAM")
print("namespace Shared")
include(lib + "LinearAlgebra/Definitions/Growth", 15, 16)
print("end Shared")
include(base + "Definitions/RAM", 5, 15)
include(base + "Definitions/RAM", 27, 113)
include(base + "Definitions/OtherModels", 4)
print("end\nnamespace SatTimeSpace.RAM")
include(base + "Models/RAM", 10, 30)
print("variable {P : List Instruction} {x : List Bool} {a : ℕ}")
include(base + "Models/RAM", 119, 127)
print("end SatTimeSpace.RAM\nnamespace SatTimeSpace")
include(base + "Models/SimulatedByRAM", 36, 46)
print("end SatTimeSpace")
for file in argv[2:] or ["Criterion.lean", "Examples.lean"]:
    print((root / file).read_text())
