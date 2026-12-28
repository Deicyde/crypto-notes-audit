"""Print precisely the declaration ranges used by the transcript."""
from pathlib import Path
from subprocess import check_output
import sys

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
shared = "notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/"
note = "notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/"
src = Path(sys.argv[1])
if check_output(["git","-C",str(src),"rev-parse","HEAD"], text=True).strip() != pin:
    raise SystemExit("Unexpected source commit")

def emit(name, start, end):
    data = check_output(["git","-C",str(src),"show",pin + ":" + name])
    if data != (src/name).read_bytes():
        raise SystemExit("Modified source " + name)
    print("\n".join(data.decode().splitlines()[start-1:end]))

print("import Std")
emit(shared+"CNF.lean",6,24)
print("end ProofSystems")
emit(shared+"Frege.lean",8,55)
emit(shared+"Frege/Basic.lean",37,42)
print("end Formula\nend ProofSystems.Frege")
print('notation "ℕ" => Nat')
emit(note+"Denial.lean",10,19)
print("namespace Superquadratic\nopen ProofSystems.Frege\nvariable {V : Type}")
emit(note+"Formulas.lean",14,30)
print("end Superquadratic")
