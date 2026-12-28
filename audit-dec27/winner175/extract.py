"""Extract only the syntax and position updates used by the check, verbatim."""
from pathlib import Path
from subprocess import check_output
from sys import argv
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
lib = "notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/"
note = "notes/000175-res-parity-interpolation/lean/ParityInterpolation/"


def part(file, *sections):
    text = check_output(["git", "-C", argv[1], "show", pin+":"+file], text=True)
    lines = text.splitlines()
    for a, b in sections:
        print("\n".join(lines[a-1:b]))


print('import Std\nnotation "ℕ" => Nat')
part(lib+"CNF.lean", (1, 32))
part(lib+"Derivation.lean", (7, 15), (22, 22))
part(lib+"ParityResolution.lean", (8, 40))
print("noncomputable section\nnamespace ParityInterpolation\nopen ProofSystems Classical")
part(note+"Definitions.lean", (41, 56))
part(note+"Refutations/Equations.lean", (21, 22), (37, 39))
part(note+"Refutations/Game.lean", (19, 22), (27, 58), (75, 118))
print("end Dispute\nend ParityInterpolation\nend")
