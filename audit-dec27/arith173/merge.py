"""Load the clause comparison against the full upstream imports."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
s = subprocess.check_output([sys.executable, "-I", "-B", str(here.parent / "trim173/assemble.py")], text=True)
print("import Arith173")
for line in s.splitlines():
    if line.startswith("import "):
        assert line.startswith("import DepthHierarchy."), line
    else:
        print(line)
