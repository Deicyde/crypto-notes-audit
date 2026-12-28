"""Recover the bodies of the majority formula dependencies from the audit pin."""
import re
from pathlib import Path
import subprocess, sys

root=Path(sys.argv[1]).resolve()
prefix='notes/000151-majority-superquadratic-formulas/lean/'
pin='a9d52cd52f439085d5bcb306a8c318cd258878e9'
assert subprocess.check_output(['git','-C',root,'rev-parse','HEAD'],text=True).strip()==pin
groups={
    'Apx151':('Slack','Approximation','SmallFormulas'),
    'Shrink151':('ParityShrinkage',),
    'Bound151':('SymmetricFunctions',),
}
batch=sys.argv[2]
seen=set()
parts=[]
needed=set()
def visit(name):
    if not name.startswith('Majority.') or name in {'Majority.Definitions.Functions',
        'Majority.Definitions.Formulas','Majority.Statements.Formulas','Majority.Background.Cube',
        'Majority.Background.FormulaSize'}:
        needed.add(name)
        return
    if name in seen: return
    path=prefix+name.replace('.','/')+'.lean'
    data=subprocess.check_output(['git','-C',root,'show',pin+':'+path],text=True)
    assert not re.search(r'^\s*(?:public import|meta import|module\b|axiom )|\b(?:sorry|admit|sorryAx|native_decide)\b',data,re.M),name
    lines=[]
    for line in data.splitlines():
        if line.startswith('import '):
            assert len(line.split())==2
            visit(line.split()[1])
        else:
            lines.append(line)
    seen.add(name)
    body='\n'.join(lines)
    count=len(re.findall(r'^(?:(?:noncomputable )?section|namespace)\b',body,re.M))-len(re.findall('^end\\b',body,re.M))
    assert count in (0,1)
    if count: assert re.search('^noncomputable section',body,re.M),name
    parts.append('\n-- '+name+'\nsection\n'+body+'\n'+'end\n'*(count+1))

previous=None
for b,roots in groups.items():
    parts.clear()
    for name in roots:
        visit('Majority.'+name)
    if b==batch:break
    previous=b
else: raise ValueError(batch)
if batch=='Bound151': assert len(seen)==46
if sys.argv[3:]==['--imports']:
    print(*sorted(n for n in needed if n.startswith('Shared.')))
elif sys.argv[3:]==['--info']:
    print(batch,len(seen),len(parts),sum(map(len,parts)),len(needed))
else:
    if previous: print('import '+previous)
    print(*('import '+n for n in sorted(needed)),sep='\n')
    print(*parts,sep='\n')
