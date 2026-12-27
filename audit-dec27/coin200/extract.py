"""Extract the pinned private-coin run, with lists for finite-set membership."""
from pathlib import Path
from subprocess import check_output
from sys import argv

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
path = "notes/000200-adaptive-coin-flipping-bound/lean/AdaptiveCoinFlipping/Definitions.lean"
text = check_output(["git", "-C", argv[1], "show", pin+":"+path], text=True).splitlines()

print("""import Std
noncomputable section
namespace AdaptiveCoinFlipping
notation "ℕ" => Nat
abbrev Finset (α : Type) := List α
structure Carrier (M : Type) where
  mem : M → Prop
instance {M : Type} : Membership M (Carrier M) := ⟨Carrier.mem⟩
structure Law (M : Type) where
  support : Carrier M
instance {α : Type} : EmptyCollection (List α) := ⟨[]⟩
theorem subset_rfl {α : Type} {x : List α} : x ⊆ x := fun _ h => h
""")
for a,b in [(19,36),(42,48),(57,62),(68,68),(111,127)]:
    print("\n".join(text[a-1:b]))
print(Path(__file__).with_name("Records.lean").read_text())
print(Path(__file__).with_name("Edges.lean").read_text())
print("end AdaptiveCoinFlipping\nend")
