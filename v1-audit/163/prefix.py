"""Prepend the pinned RAM semantics to Prefix.lean. No checkout edits."""
from pathlib import Path
from subprocess import check_output
from sys import argv

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
src = "notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/RAM.lean"
lines = check_output(["git", "-C", argv[1], "show", pin + ":" + src]).decode().splitlines()
print("""import Std
set_option autoImplicit false
notation "ℕ" => Nat
namespace SatTimeSpace
-- Natural-number versions of the two Mathlib operations.
def Pi.single (i a j : Nat) : Nat := if j = i then a else 0
def Function.update (f : Nat → Nat) (i a j : Nat) : Nat := if j = i then a else f j
""")
assert lines[26] == "namespace RAM" and lines[98].strip() == "| none => C"
print("\n".join(lines[26:99]))
print(Path(__file__).with_name("Prefix.lean").read_text())
