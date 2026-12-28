"""Rebuild the last reduction from the two stated rank bounds, using degree one."""
from pathlib import Path
from subprocess import check_output
import sys
root=Path(sys.argv[1])
pin='a9d52cd52f439085d5bcb306a8c318cd258878e9'
audit=Path(sys.argv[2])
def source(name):
    path='notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/'+name+'.lean'
    return check_output(['git','-C',root,'show',pin+':'+path]).decode().splitlines()

print('''import FregeModP.LowerBounds.Pigeons
import FregeModP.Background.Formulas
import Shared.LinearAlgebra.GrowthTactic
''')
local=(audit/'pigeonhole/Locality.lean').read_text()
assert local.startswith('import FregeModP.LowerBounds.Locality\n')
print(local.split('\n',1)[1])
print('end')
statements=source('Statements')
for start,stop in [(15,29),(75,105),(116,130)]:
    print('\n'.join(statements[start-1:stop]))
print('end FregeModP\nend')
print('\n'.join(source('LowerBounds/Asymptotics')[2:]))
print('end')
lower='\n'.join(source('LowerBounds')[11:])
for name in ['explicit_bound','bound_of_degree','asymptotic_bound','bound_of_locallyTrue',
             'pigeonhole_lower_bound','onto_lower_bound','growing_depth','many_pigeons']:
    assert lower.count('theorem '+name+' ')==1
    lower=lower.replace('theorem '+name+' ','theorem '+name+' (small_rank : SmallRank) (large_rank : LargeRank) ')
for name,times in [('explicit_bound',1),('bound_of_degree',2),('asymptotic_bound',1),('bound_of_locallyTrue',3)]:
    assert lower.count(':= '+name+' ')==times
    lower=lower.replace(':= '+name+' ',':= '+name+' small_rank large_rank ')
for old,new,n in [('d 1 le_rfl 2 one_le_two','d 1 le_rfl 1 le_rfl',1),
                  ('(c := 2) prime F le_rfl one_le_two','(c := 1) prime F le_rfl le_rfl',1),
                  ('.interprets','.exactInterprets',2)]:
    assert lower.count(old)==n
    lower=lower.replace(old,new)
print(lower)
print('end')
print('''
namespace FregeModP
theorem joint_check (s : SmallRank) (l : LargeRank) :
    PigeonholeLowerBound ∧ OntoLowerBound ∧ GrowingDepth ∧ ManyPigeons :=
  ⟨pigeonhole_lower_bound s l, onto_lower_bound s l, growing_depth s l, many_pigeons s l⟩
#print axioms explicit_bound
#print axioms asymptotic_bound
#print axioms pigeonhole_lower_bound
#print axioms onto_lower_bound
#print axioms growing_depth
#print axioms many_pigeons
#print axioms joint_check
end FregeModP
''')
