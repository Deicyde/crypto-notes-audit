"""Assemble the pinned Lean declarations used in the walk and the audit's proof."""
from pathlib import Path
import subprocess
import sys

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
src = Path(sys.argv[1]).resolve()
root = Path("notes/000153-matching-monotone-exponential/lean/MonotoneMatching")
def excerpt(name, start, end):
    f = root / (name + ".lean")
    raw = subprocess.check_output(["git", "-C", str(src), "show", pin + ":" + f.as_posix()])
    if raw != (src / f).read_bytes():
        raise ValueError("Source checkout differs from the pin")
    return "\n".join(raw.decode().splitlines()[start - 1:end])

print("import Mathlib.Data.Finset.Card")
print("import Mathlib.Algebra.Group.Pi.Basic")
print("import Mathlib.Data.Fintype.Card")
print(excerpt("Definitions", 14, 37))
print("end MonotoneMatching")
print(excerpt("Circuits/Basic", 5, 7))
print(excerpt("Circuits/Basic", 19, 29))
print("end MonotoneMatching.MonotoneCircuit")
print(excerpt("Lifting/Liar", 10, 34))
print(excerpt("Graph/Pigeons", 10, 14))
print(excerpt("Graph/Pigeons", 26, 29))
print("end MonotoneMatching")
print(excerpt("Lifting/Walk", 13, 32))
print("end MonotoneMatching")
print(Path(__file__).with_name("Walk.lean").read_text())
