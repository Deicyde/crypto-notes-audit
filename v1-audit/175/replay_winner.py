"""Extract Note 175's exact game declarations and dialogue recurrence from Git."""
from pathlib import Path
from subprocess import check_output
from sys import argv

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
note = "notes/000175-res-parity-interpolation/lean/ParityInterpolation/"

def part(file, lo, hi):
    s = check_output(["git","-C",argv[1],"show",pin+":"+note+file]).decode()
    print("\n".join(s.splitlines()[lo-1:hi]))

print("import Mathlib.Data.Finset.Card\nimport Mathlib.Logic.Relation")
print("namespace ParityInterpolation\nopen Finset")
part("Definitions.lean",41,56)
part("Definitions.lean",62,78)
print("section\nvariable (nextQuestion : ℕ → V → List (V × Node V) → V)")
part("Games/Exploring.lean",83,86)
print("end")
print(Path(__file__).with_name("Winner.lean").read_text())
