"""Copy source declarations, with proofs, from the pinned git object database."""
from pathlib import Path
import subprocess, sys

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
root = "notes/000180-mapping-class-conjugacy-gi-equivalent/lean/MappingClasses/"
def part(name, start, end):
    s = subprocess.check_output(["git", "-C", sys.argv[1], "show", pin+":"+root+name+".lean"])
    print(b"".join(s.splitlines(keepends=True)[start-1:end]).decode(), end="")
print("""import Minimum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

noncomputable section
namespace MappingClasses""")
part("Definitions",235,240)
print("namespace Hardness\nopen Finset Sum\nsection")
part("Hardness/Homology",55,65)
print("end\nsection")
part("Hardness/Graphs",14,75)
print("end\nsection")
part("Hardness/Matrix",20,74)
print("end\nend Hardness\nend MappingClasses\nend")
print(Path(__file__).with_name("Form.lean").read_text(),end="")
