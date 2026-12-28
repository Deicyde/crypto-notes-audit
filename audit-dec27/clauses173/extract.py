"""Extract the original list calculus, defender interface and baseline line proof."""
import pathlib
import subprocess
import sys

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
root = pathlib.Path(sys.argv[1]).resolve()
here = pathlib.Path(__file__).resolve().parent
shared = "notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/"
dh = "notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/"


def git(*args):
    return subprocess.check_output(["git", "-C", root, *args], text=True)


def read(path, *ranges):
    lines = git("show", pin + ":" + path + ".lean").splitlines()
    return "\n".join(line for lo, hi in ranges for line in lines[lo-1:hi])


if git("rev-parse", "HEAD").strip() != pin:
    raise SystemExit("wrong source pin")
print("""import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.ByContra""")
print(read(shared + "CNF", (6, 32)))
print(read(shared + "Derivation", (7, 22)))
print(read(shared + "Derivation/Basic", (7, 26)))
print("end Derivation\nend ProofSystems")
print(read(dh + "Definitions/SequentCalculus", (10, 75)))
print(read(dh + "Formulas/ThreeCNF", (7, 14)))
print("end DepthHierarchy")
print(read(dh + "Sequents", (7, 42), (80, 113)))
print("end DepthHierarchy.LK")
print(read(dh + "LowerBound/Defender", (11, 32)).replace("ProofSystems Complexity LK", "ProofSystems LK"))
print("end DepthHierarchy")
print(read(dh + "LowerBound/Sequent", (9, 109)))
print((here / "Support.lean").read_text())
