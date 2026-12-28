"""Read the eight loop bounds of the pinned referee and the audit's name and padding functions."""
from pathlib import Path
from subprocess import check_output
from sys import argv
import re

source = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
audit = 'c3cf57fe02bdcadef2afb3afc36764d58800d9e6'
def read(repo, rev, name):
    return check_output(['git','-C',repo,'show',rev+':'+name+'.lean']).decode().splitlines()

def include(name, a, b):
    print('\n'.join(read(argv[2],audit,name)[a-1:b]))

print('''import Std
namespace RefereeAudit
notation "ℕ" => Nat
''')
enc = read(argv[1],source,'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding')
print('\n'.join(enc[131:134]).removeprefix('@[ext] '))
cnf = read(argv[1],source,'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CNF')
print('\n'.join(cnf[8:16]))
print('namespace Pieces')
include('note-160-strict/Piece',19,35)
pack = read(argv[2],audit,'note-160-strict/Piece')[40:52]
# The Std simplifier reports this single Mathlib simp argument as unused.
print('\n'.join(pack).replace('Function.comp_apply,',''))
print('end Pieces')
include('note-160-strict/Combine',15,18)
include('note-160-strict/Alternation',15,17)
include('note-160-layout/Thin',15,15)
include('note-160-layout/Thin',17,17)
include('note-160-strict/Sparse',17,17)
include('note-160-layout/FreshPadding',19,19)
referee = read(argv[1],source,'notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Referee')
rows = ' '.join(' '.join(referee[18:54]).split())
cases = re.split(r'case (\w+) => exact \.rule ', rows)
assert cases[1::2] == ['ends','choice','state','name','lowest','adds','highest','content']
bounds = []
term = r'(\(fun _ => 1\)|L|r)'
for rule in cases[2::2]:
    m = re.search(' '+term+' '+term+r' \(fun [^()]*? => \(⟨',rule)
    if not m: raise ValueError(rule)
    bounds.append(f'(({m[1]}) (), ({m[2]}) ())')
print('''def sizes (time digits : ℕ) : List (ℕ × ℕ) :=
  let r : Unit → ℕ := fun _ => time
  let L : Unit → ℕ := fun _ => digits
  ['''+',\n   '.join(bounds)+']')
print((Path(__file__).resolve().parent/'Table.lean.in').read_text())
