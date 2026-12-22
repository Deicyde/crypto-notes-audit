"""Generate LiftingCheck.lean from the named upstream checkout and Body.txt."""
from pathlib import Path
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
rev = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
assert subprocess.check_output(['git', '-C', str(root), 'rev-parse', 'HEAD'], text=True).strip() == rev
src = root / 'notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds'
here = Path(__file__).resolve().parent
p = 'Basics/Projections'
s = 'Basics/Strategies'

def lines(mod, a, b):
    file = src/(mod+'.lean')
    raw = file.read_text().splitlines()[a-1:b]
    return f'\n-- Upstream {mod}.lean, lines {a}–{b}\n' + '\n'.join(raw) + '\n'

pre = '''import Std

/- Lean 4.34.1. Source extracts from anthropics/crypto-notes, note 172,
   a9d52cd52f439085d5bcb306a8c318cd258878e9 (see LICENSE-MIT).
   Std-only harness. Set membership uses function application, literal
   assignments are pairs, and set builder notation is expanded once.
   The added proofs start after the final source excerpt. -/
noncomputable section
namespace CircuitBounds
local notation "ℕ" => Nat
abbrev Set (A : Type) := A → Prop
instance {A : Type} : Membership A (Set A) := ⟨fun s a => s a⟩
abbrev PartialAssignment (A : Type) := List (A × Bool)
variable {V V' V'' : Type}
'''
pre += lines(p,15,40) + lines(p,79,83) + lines(p,90,98) + lines(p,116,126)
pre += lines(p,131,155) + lines('Lifting',28,30)
pre += lines(s,13,13) + lines(s,20,29)
pre += lines('Definitions',30,32) + lines('Definitions',44,51)
pre += lines('Seeded/Circuits',11,69).replace('{Γ | ∃ α g, Γ = U.constraint f α g}', 'fun Γ => ∃ α g, Γ = U.constraint f α g')
pre += '\nend SeededCircuit\nend CircuitBounds\n\n'
(here/'LiftingCheck.lean').write_text(pre+(here/'Body.txt').read_text())
