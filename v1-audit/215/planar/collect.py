"""Replay Corollary 1.5 of Note 215 and a second proof."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'CircularFlows': 'notes/000215-modulo-orientations-from-networks/lean',
}
modules = {}


def visit(name):
    if name == 'Mathlib' or name in modules:
        return
    path = Path(dirs[name.split('.')[0]], *name.split('.')).with_suffix('.lean')
    src = subprocess.check_output(['git', '-C', root, 'show', f'{pin}:{path}']).decode()
    for dep in re.findall(r'^import (\S+)', src, re.M):
        visit(dep)
    modules[name] = re.sub(r'^import .*\n', '', src, flags=re.M)


def section(name, body):
    print(f'\n-- {name}\nsection\n' + body + '\nend\n' * (1 + body.splitlines().count('noncomputable section')))



visit('CircularFlows.Planar')
names = list(modules)
assert len(names) == 48
mode = sys.argv[2]
here = Path(__file__).resolve().parent
groups = {
    'Graphs': ('Mathlib', 0, 12),
    'Linear': ('Mathlib', 12, 19),
    'Currents': ('Graphs\nimport Linear', 19, 29),
    'Flows': ('Currents', 29, 38),
    'Odd': ('Flows', 38, 40),
    'Plane': ('Flows', 40, 45),
    'Original': ('Odd\nimport Plane', 45, 48),
    'Revised': ('Odd\nimport Plane', 45, 48),
}
parent, lo, hi = groups[mode]
print('import ' + parent)


def read(name):
    return (here / (name + '.lean')).read_text()


for name in names[lo:hi]:
    body = modules[name]
    if mode == 'Revised' and name == 'CircularFlows.Planar.GridMinor':
        print(read('Branches'))
        body = body.replace('    (stars :', '    (hasRoot : ∀ x, root x ∈ star x)\n    (stars :')
        body = body.replace('Nonempty (H.Minor Γ)', '(∃ M : H.Minor Γ, Rooted M)')
        a = body.index('  refine ⟨⟨x, y⟩, eq,')
        b = body.index('/-- **Some orientation', a)
        body = body[:a] + """  have injective : Function.Injective a := by
    intro e e' same
    apply Subtype.ext
    rw [← eq, ← eq, disjoint (tail e).mem (same ▸ (tail e').mem), disjoint (head e).mem (same ▸ (head e').mem)]
  let M : Multigraph.Minor (⟨x,y⟩ : Multigraph V G.edgeSet) Γ :=
    ⟨branch, root, ⟨a, injective⟩, disjoint, tail, head⟩
  obtain ⟨N,hN,-⟩ := trim M (fun v => Or.inl (Multigraph.ReachableIn.refl (hasRoot v)))
  exact ⟨⟨x,y⟩,eq,N,hN⟩

""" + body[b:]
        body = body.replace('Nonempty (H.Minor (grid N))', '(∃ M : H.Minor (grid N), Rooted M)')
        body = body.replace('(fun e => T (.inr e))', '(fun e => T (.inr e)) (fun x => ?_)')
        body = body.replace('  · -- The stars are disjoint.', """  · exact (walk (.inl x) (fun _ => D.point x) 0 0 le_rfl continuousOn_const
      (fun _ _ => .inl (.inl rfl))).mem
  · -- The stars are disjoint.""")
    if mode == 'Revised' and name == 'CircularFlows.Planar':
        print(read('Labels'))
        print(read('Transfer'))
        body = body[:body.index('open Fin.CommRing in')].replace('⟨minor⟩', '⟨minor, _rooted⟩')
        body += read('Endpoint')
    section(name, body)

if len(sys.argv) == 4:
    assert sys.argv[3] == 'trace' and mode in ('Original', 'Revised')
    print(read('Trace'))
    if mode == 'Revised':
        extra = 'trim direct_flow round_scaled integer_tension labels_iff_flow labels_iff_cycle residue_step cycle_iff_flow cycle_iff_orientation'
    else:
        extra = 'homomorphism_of_potential'
    for n in extra.split():
        print('#check CircularFlows.' + n)
        print('#print axioms CircularFlows.' + n)
