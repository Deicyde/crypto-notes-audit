"""Copy the pinned declarations byte for byte. Only imports and section wrappers differ."""
from pathlib import Path
import sys
base = Path(sys.argv[1]) / "notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds"

def take(name, *pairs):
    lines = (base / (name + ".lean")).read_text().splitlines()
    for a,b in pairs:
        print("\n".join(lines[a-1:b]), end="\n\n")

print("""import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.WellFounded

noncomputable section""")
cnf = base.parents[2] / "000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CNF.lean"
print("\n".join(cnf.read_text().splitlines()[5:24]))
print("end ProofSystems\nnamespace CircuitBounds\nopen ProofSystems")
take("Definitions", (30,32), (44,51))
take("Basics/Projections", (11,24))
print("end Atom")
take("Basics/Projections", (58,59), (79,83), (125,133), (141,145))
print("end CircuitBounds")
take("Seeded/Circuits", (10,50), (54,69), (74,77))
print("end SeededCircuit\nend CircuitBounds")
take("Seeded", (9,15))
print("end CircuitBounds")
take("Seeded/Wires", (10,25))
print("end Design\nend CircuitBounds")
take("Seeded/Realization", (9,10), (103,117))
print("end CircuitBounds")
take("Masking/Edges", (10,18))
take("Masking/EdgeGates", (13,14))
print("end CircuitBounds.Masking")
take("Masking/Values", (9,38), (60,82))
print("end Strings\nend CircuitBounds.Masking")
take("Masking/Wires", (10,17), (23,28), (38,40))
print("end Layer\nend CircuitBounds.Masking\nend")
for name, imp in [("Complete", "CircuitBounds.Masking.Wires"), ("Decode", "Complete")]:
    src = Path(name + ".lean").read_text()
    imports = "import " + imp + "\n" + ("import CircuitBounds.Seeded\n" if name == "Decode" else "")
    assert src.startswith(imports)
    print(src[len(imports):], end="\nend\n")
