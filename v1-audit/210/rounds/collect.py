"""Assemble the original correction proof and a second route using its rounds."""
import sys
import subprocess
from pathlib import Path

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
here = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve()
folder = "notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/"
shared = "notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/"


def read(path):
    data = subprocess.check_output(["git", "-C", root, "show", f"{pin}:{path}"])
    assert data == (root / path).read_bytes()
    return data.decode()


def g(name):
    return read(folder + name + ".lean")


def body(code):
    print("section")
    print("".join(line for line in code.splitlines(True) if not line.startswith("import ")))
    print("end\n" * (1 + code.splitlines().count("noncomputable section")))


print("import Mathlib")
print("import Shared.LinearAlgebra.Subspaces")
print("import Shared.Probability.Basic")
print("import Shared.Probability.Concentration.Jensen")
body(read(shared + "LinearAlgebra/Rank.lean"))
for module in ["Definitions", "Statements", "Background/Averages", "Background/Dimension",
               "Background/PrimeField", "LinearityTest/RankModulo", "LinearityTest/OneSide"]:
    body(g(module))
corr = g("LinearityTest/Correction")
body(corr)
linear = g("LinearityTest")
body(linear)
print("namespace GowersFour")
exports = "\n".join(g("Main").splitlines()[16:19])
print(exports)
print("end GowersFour")

# Replay the same proof, retaining the two bounds before the last rounding.
before, step = corr.split("theorem exists_correction ")
step = "theorem precise_round " + step
assert step.count("3 / 4 * defect φ") == step.count("10 ^ 6 * defect φ") == 1
step = step.replace("3 / 4 * defect φ", "43 / 60 * defect φ")
step = step.replace("10 ^ 6 * defect φ", "871260 * defect φ")
print("noncomputable section\nopen BigOperators Finset Matrix\nnamespace GowersFour")
print("variable {F G ι κ : Type} [Field F] [AddCommGroup G] [Fintype G] [Fintype ι] [Fintype κ]")
print("variable {φ : G → Matrix ι κ F}")
print(step)
print("end")
print((here / "Rounds.lean").read_text())
# Reuse the three interfaces, but replace the minimization with finite iteration.
tail = "\n".join(linear.splitlines()[70:])
assert tail.count("exists_additive odd") == 1
tail = tail.replace("exists_additive odd", "Rounds.terminate odd")
tail = tail.replace("linearity_test", "via_rounds")
print("noncomputable section\nopen BigOperators Finset Matrix\nnamespace GowersFour")
print(tail)
print("end")
print("namespace GowersFour")
print(exports.replace("linearity_test", "via_rounds")
      .replace("rankLinearityTest", "round_average")
      .replace("worstCaseLinearityTest", "round_pointwise"))
print("end GowersFour")
print((here / "Trace.lean").read_text())
