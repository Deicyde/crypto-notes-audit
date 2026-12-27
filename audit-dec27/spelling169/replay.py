"""Insert exact definitions from the pinned source. No checkout changes needed."""
from pathlib import Path
from subprocess import check_output
import sys
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
shared = "notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/"
note = "notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/"

def part(path, first=1, last=None):
    blob = check_output(["git", "-C", sys.argv[1], "show", pin + ":" + path])
    print("\n".join(line for line in blob.decode().splitlines()[first-1:last] if not line.startswith("import ")))

print("import Std\nset_option autoImplicit false")
for name in ["CNF.lean", "Derivation.lean", "Frege.lean"]:
    part(shared + name)
part(shared + "Frege/Basic.lean", 7, 14)
part(shared + "Frege/Basic.lean", 23, 23)
part(shared + "Frege/Basic.lean", 37, 42)
print("end Formula\nend ProofSystems.Frege\nnotation \"ℕ\" => Nat")
part(note + "Tseitin.lean", 8, 18)
part(note + "Formulas.lean", 14, 24)
print("end Superquadratic")
part(note + "ExtendedFrege.lean")
print(Path(__file__).with_name("Spine.lean").read_text())
