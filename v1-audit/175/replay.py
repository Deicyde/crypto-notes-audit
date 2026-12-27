"""Emit a standalone Lean file from the exact upstream commit and local proof."""
from pathlib import Path
from subprocess import check_output
from sys import argv

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
lib = "notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/"
note = "notes/000175-res-parity-interpolation/lean/ParityInterpolation/"

def read(file):
    return check_output(["git", "-C", argv[1], "show", pin + ":" + file]).decode()

enc = read(lib + "Encoding.lean").splitlines()
print("import Std\nnotation \"ℕ\" => Nat\nset_option autoImplicit false")
print(read(lib + "TuringMachine.lean"))
# Std omits this Mathlib lemma used by the list instance.
print("""
theorem List.map_injective_iff {α β : Type} {f : α → β} :
    Function.Injective (List.map f) ↔ Function.Injective f := by
  constructor
  · intro h x y eq
    have e : [x] = [y] := h (by simp [eq])
    exact (List.cons.inj e).1
  · intro h l r
    induction l generalizing r with
    | nil => cases r <;> simp
    | cons a l ih =>
      cases r with
      | nil => simp
      | cons b r =>
        intro e
        have u := List.cons.inj e
        rw [h u.1, ih u.2]
""")
for start, end in ((15, 66), (71, 95), (98, 100), (103, 105), (115, 117)):
    print("\n".join(enc[start - 1:end]))
print("end Complexity\nnamespace ParityInterpolation\nopen Complexity")
defs = read(note + "Definitions.lean").splitlines()
for start, end in ((41, 60), (89, 93)):
    print("\n".join(defs[start - 1:end]))
print(Path(__file__).with_name("Transport.lean").read_text())
