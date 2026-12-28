"""Replay the finite count identities on the upstream sample definitions."""
from pathlib import Path
import subprocess
import sys

src = Path(sys.argv[1])
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
path = "notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/LargerClasses/ZeroError.lean"
raw = subprocess.check_output(["git", "-C", str(src), "show", pin + ":" + path])
if (src / path).read_bytes() != raw:
    raise ValueError("The source differs from the pin")
print("""import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
noncomputable section
namespace MALowerBound
open Finset Classical""")
print("\n".join(raw.decode().splitlines()[19:32]))
print("end Samples")
print(Path(__file__).with_name("Sample.lean").read_text())
