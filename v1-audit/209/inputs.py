"""Print the two pinned probability conversions and the general lower bound."""
from pathlib import Path
from subprocess import check_output
import sys

source = Path(sys.argv[1]).resolve()
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
prefix = "notes/000209-or-probabilistic-degree-real/lean/OrDegree/"

def excerpt(name, ranges):
    path = f"{prefix}{name}.lean"
    lines = check_output(["git", "-C", source, "show", f"{pin}:{path}"]).decode().splitlines()
    for lo, hi in ranges:
        print("\n".join(lines[lo-1:hi]))

print("import Original\nsection")
excerpt("Sanity", [(7, 11), (23, 23), (59, 113)])
print("end OrDegree\nend")
excerpt("Main", [(8, 10), (17, 23), (73, 73)])
