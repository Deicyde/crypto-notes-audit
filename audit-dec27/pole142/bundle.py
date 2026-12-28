"""Group source modules into sections without modifying their declarations."""
import re,subprocess,sys
from pathlib import Path
root=Path(sys.argv[1]).resolve()
pin='a9d52cd52f439085d5bcb306a8c318cd258878e9'
prefix='notes/000142-four-sphere-recognition-undecidable/lean/'
assert subprocess.check_output(['git','-C',root,'rev-parse','HEAD'],text=True).strip()==pin
# The named boundary modules are built by Lake with their ordinary imports.
original=set(('''Codes Consequences.FiveManifolds Consequences.Separation Definitions.Complexes
Definitions.Knots Definitions.Smooth Groups.Amalgams Groups.Basic Groups.Defs
Homotopy.Equivalence Homotopy.Gluing Homotopy.Marking Homotopy.Paths Homotopy.Spheres
KnotGroup.NontrivialCase KnotGroup.Parameters KnotGroup.Relations KnotGroup.Trefoils
KnotGroup.TrivialCase Semilinear.Cells Semilinear.Tactic Triangulation.Bridge
Triangulation.Realization Triangulation.Sphere Tubes.Basic''').split())
batches={'Start142':18,'Slides142':28,'Spin142':41,'Poly142':51,'Hom142':60,'End142':67}
blocks=[]
seen=set()
def visit(name):
    if name in seen: return
    seen.add(name)
    path=prefix+name.replace('.','/')+'.lean'
    src=subprocess.check_output(['git','-C',root,'show',pin+':'+path],text=True)
    assert not re.search(r'^(?:module\b|\s*(?:public import|meta import|axiom |unsafe |partial ))|\b(?:sorry|admit|sorryAx|native_decide|run_tac)\b',src,re.M),name
    lines=[]
    imports=set()
    for line in src.splitlines():
        if line.startswith('import '):
            tag,dep=line.split()
            if dep.startswith('FourSphere.') and dep[11:] not in original:
                visit(dep)
            else:
                imports.add(dep)
        else: lines.append(line)
    body='\n'.join(lines)
    count=len(re.findall(r'^(?:(?:noncomputable )?section|namespace)\b',body,re.M))-len(re.findall(r'^end\b',body,re.M))
    assert count in (0,1) and (not count or re.search('^noncomputable section',body,re.M)),name
    blocks.append((name,imports,'\n-- '+name+'\nsection\n'+body+'\n'+'end\n'*(count+1)))
visit('FourSphere.Main')
assert len(blocks)==67,len(blocks)
external=sorted(set.union(*(i for n,i,b in blocks)))
assert {x[11:] for x in external if x.startswith('FourSphere.')}==original
task=sys.argv[2]
if task=='imports':
    print(*(x for x in external if x.startswith(('Shared.','FourSphere.'))))
elif task=='list':
    for b,i in batches.items(): print(b,i,blocks[i-1][0])
else:
    assert task in batches
    start=0
    previous=None
    for b,i in batches.items():
        if b==task: break
        previous=b
        start=i
    section=blocks[start:i]
    if previous:print('import '+previous)
    for dep in sorted(set.union(*(imp for _,imp,_ in section))):print('import '+dep)
    for _,_,body in section:print(body)
