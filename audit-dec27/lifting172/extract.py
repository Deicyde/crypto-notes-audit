"""Build a Std-only replay file from the pinned 172 definitions and audit bodies."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
root = Path(sys.argv[1])/'notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds'


def part(module, start, end):
    lines = (root/(module+'.lean')).read_text().splitlines()
    return f'\n-- {module}.lean lines {start}-{end}\n' + '\n'.join(lines[start-1:end]) + '\n'


base = """import Std
noncomputable section
namespace CircuitBounds
local notation "ℕ" => Nat
abbrev Set (A : Type) := A → Prop
instance {A : Type} : Membership A (Set A) := ⟨fun s a => s a⟩
variable {V V' V'' : Type}
"""
base += part('Basics/Projections',15,24) + 'end Atom\n'
base += part('Basics/Projections',79,83)
base += part('Basics/Projections',125,126) + part('Basics/Projections',131,143)
base += part('Definitions',30,32) + part('Definitions',44,51)
base += part('Seeded/Circuits',11,69).replace('{Γ | ∃ α g, Γ = U.constraint f α g}',
                                              'fun Γ => ∃ α g, Γ = U.constraint f α g')
base += 'end SeededCircuit\nvariable {X : Type}\n'
base += part('Seeded/Wires',13,25) + 'end Design\n'
base += part('Seeded/Realization',46,50) + 'end CircuitBounds\n'
pin = (here/'Pin.lean').read_text().partition('noncomputable section')[2].partition('-- Native extension')[0]
design = (here/'DesignPin.lean.in').read_text()
tap = (here/'Tap.lean.in').read_text()
Path(sys.argv[2]).write_text(base + pin + design + tap)
