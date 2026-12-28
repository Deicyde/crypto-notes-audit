"""Check the six project dependencies from source, then the pair and audit proofs."""
from pathlib import Path
import subprocess
import sys

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
here = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve()
folder = "notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/"
shared = "notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/"


def read(path):
    data = subprocess.check_output(["git", "-C", root, "show", f"{pin}:{path}"])
    assert data == (root / path).read_bytes()
    return data.decode().splitlines()


print("import Mathlib")
for path in [shared + "ProofSystems/CNF.lean"] + [
    folder + name + ".lean" for name in [
        "Definitions/RAM", "Definitions/Formulas", "Background/Programs",
        "LocalReduction/Constraints", "Encodings/DistinctVariables"
    ]
]:
    print("section")
    print("\n".join(line for line in read(path) if not line.startswith("import ")))
    print("end")

print("\n".join(read(folder + "Encodings/LocalEncoding.lean")[9:17]))
print("end SatTimeSpace")
print("\n".join(read(folder + "Encodings.lean")[16:43]))
print("end SatTimeSpace")
for name in ["Indices", "Header", "Targets", "Trace"]:
    code = (here / (name + ".lean")).read_text()
    print(code.removeprefix("import SatTimeSpace.Encodings.DistinctVariables\n"))
