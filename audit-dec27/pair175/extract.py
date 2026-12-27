"""Read unmodified core declarations from the pinned source tree."""
from pathlib import Path
from subprocess import check_output
from sys import argv

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
shared = "notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/"
note = "notes/000175-res-parity-interpolation/lean/ParityInterpolation/"

def take(path, a, b):
    src = check_output(["git", "-C", argv[1], "show", pin+":"+path], text=True)
    print("\n".join(src.splitlines()[a-1:b]))

print("import Std\nnotation \"ℕ\" => Nat")
take(shared+"CNF.lean", 1, 32)
take(shared+"Derivation.lean", 7, 15)
take(shared+"Derivation.lean", 22, 22)
take(shared+"ParityResolution.lean", 8, 40)
print("namespace ParityInterpolation\nopen ProofSystems")
take(note+"Definitions.lean", 20, 20)
take(note+"Definitions.lean", 33, 35)
print("end ParityInterpolation")
gate = shared.removesuffix("ProofSystems/")+"Complexity/Definitions/Circuit.lean"
take(gate, 1, 88)
take(gate, 109, 109)
take(gate, 114, 115)
print("end GateSet\nend Complexity")
print(Path(__file__).with_name("Guard.lean").read_text())
print(Path(__file__).with_name("CircuitCount.lean").read_text())
