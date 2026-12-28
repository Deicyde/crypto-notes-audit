"""Load the pinned definition of view combination on the Boolean coordinates."""
from pathlib import Path
import sys
source = Path(sys.argv[1])/'notes/000143-beyond-five-n-gates/lean/FiveNGates'
def span(name, a, b):
    return '\n'.join((source/name).read_text().splitlines()[a-1:b])+'\n'
s = '''import Std
namespace FiveNGates
local notation "ℕ" => Nat
abbrev F2 := Bool
'''
s += span('Definitions.lean', 20, 21)
s += '''variable {n : ℕ} {β : Type}
instance : Add (BitString n) := ⟨fun x y i => (x i ^^ y i)⟩
'''
s += span('Decompositions.lean', 69, 72)
s += 'end FiveNGates\n'
Path(sys.argv[2]).write_text(s)

bits = Path(sys.argv[1])/'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Bits.lean'
c = '''namespace Complexity
local notation "ℕ" => Nat
abbrev F2 := Bool
structure Set (X : Type) where
  pred : X → Prop
instance {X : Type} : Membership X (Set X) := ⟨fun s x => s.pred x⟩
instance {X : Type} : Insert X (Set X) := ⟨fun x s => ⟨fun y => y = x ∨ y ∈ s⟩⟩
'''
c += '\n'.join(bits.read_text().splitlines()[45:50])+'\nend Complexity\n'
Path(sys.argv[2]).write_text(s+c)
