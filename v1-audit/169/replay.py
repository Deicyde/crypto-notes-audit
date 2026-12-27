"""Assemble the Lean replay from unmodified pinned definitions and local proof."""
from pathlib import Path
from subprocess import check_output
import sys

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
shared = "notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/"
note = "notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/"

def read(path):
    return check_output(["git", "-C", sys.argv[1], "show", pin + ":" + path]).decode()

print("import Std\nset_option autoImplicit false")
for file in ("CNF.lean", "Derivation.lean", "Frege.lean"):
    print("\n".join(x for x in read(shared + file).splitlines() if not x.startswith("import ")))
print('notation "ℕ" => Nat\nnamespace Arity\nopen ProofSystems ProofSystems.Frege\nvariable {V : Type}')
print("\n".join(read(note + "Definitions/Formulas.lean").splitlines()[25:30]))
print(read(note + "Balancing/Inferences.lean").splitlines()[65])
print(Path(__file__).with_name("Arity.lean").read_text())
