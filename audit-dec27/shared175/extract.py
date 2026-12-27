"""Assemble Std plus unmodified declarations from the pinned source and audit proofs."""
from pathlib import Path
from subprocess import check_output
from sys import argv

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
library = "notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/"
note = "notes/000175-res-parity-interpolation/lean/ParityInterpolation/"

def extract(file, *sections):
    lines = check_output(["git", "-C", argv[1], "show", pin + ":" + file], text=True).splitlines()
    for start, stop in sections:
        print("\n".join(lines[start - 1:stop]))

print('import Std\nnotation "ℕ" => Nat')
extract(library + "CNF.lean", (1, 32))
extract(library + "Derivation.lean", (7, 15), (22, 22))
extract(library + "ParityResolution.lean", (8, 40))
print("namespace ParityInterpolation\nopen ProofSystems")
extract(note + "Refutations/Equations.lean", (19, 22))
extract(note + "Definitions.lean", (33, 35))
extract(note + "Refutations/Game.lean", (19, 22), (30, 43))
print("end Dispute\nsection")
extract(note + "Refutations/Renumbering.lean", (15, 15), (34, 41))
print("end\nend ParityInterpolation")
print(Path(__file__).with_name("First.lean").read_text())
