"""Produce standalone strengthened declarations from a clean pinned checkout."""
import sys
import subprocess
from pathlib import Path

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
root = Path(sys.argv[1]).resolve()
prefix = "notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/"

def segment(filename, start, stop):
    s = subprocess.check_output(["git","-C",str(root),"show",f"{pin}:{prefix}{filename}.lean"],text=True)
    return "\n".join(s.splitlines()[start-1:stop])

def once(s, before, after):
    assert s.count(before)==1, before
    return s.replace(before, after)

print("""import RamLinearTime.Speedup
import RamLinearTime.InMemory.Speedup

namespace RamLinearTime
open Complexity.WordRAM
""")
for mem in (False,True):
    name = "InMemorySpeedup" if mem else "Speedup"
    thm = "inMemorySpeedup" if mem else "speedup"
    s = segment("Statements",57,64) if mem else segment("Statements",38,44)
    s = once(s, "def "+name+" :", "def Wide"+name+" :")
    s = once(s, "(C K : ℕ),", "(C K : ℕ), 1 ≤ C ∧")
    s = once(s, "(∀ y ∈ strings", "x.length + t + m + (t + 1) * (t + 1) < 2 ^ w ∧\n"+("      " if mem else "    ")+"(∀ y ∈ strings")
    p = segment("InMemory/Speedup",189,223) if mem else segment("Speedup",88,111)
    p = once(p, f"theorem {thm} : {name}", f"theorem wide{name} : Wide{name}")
    p = once(p, "V.C + 1, K * 5,", "V.C + 1, K * 5, Nat.succ_pos _,")
    p = once(p, "  refine ⟨fun y hy u ", "  refine ⟨by omega, fun y hy u ")
    print(s)
    print("\nopen InMemory in" if mem else "")
    print(p+"\n")
    print("#print axioms wide"+name+"\n")
print("end RamLinearTime")
print(Path(__file__).with_name("Counted.lean.inc").read_text())
