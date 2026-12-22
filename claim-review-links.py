import re
from pathlib import Path
from collections import Counter
from functools import lru_cache
root=Path(__file__).parent/'source'/'notes'
@lru_cache(maxsize=4000)
def srclines(f): return f.read_text().splitlines() if f.is_file() else []
def test(row,md):
 name,src,no=row
 lines=srclines((md.parent/src).resolve())
 if not lines: return 'missing file',''
 if int(no)>len(lines):return 'bad line',''
 line=lines[int(no)-1]
 if name.removeprefix('«').removesuffix('»').split('.')[-1] in line: return 'match',line
 return 'other',line
for n in [1,2,13]:
 d=next(root.glob(f'{n:06d}*'))/('lean' if n!=2 else 'proofs')
 mds=[m for m in d.rglob('THEOREMS.md') if 'check' not in m.parts and 'controls' not in m.parts and 'Control' not in m.parts]
 c=Counter(); bad=[];paths=[]
 for m in mds:
  for i,line in enumerate(m.read_text().splitlines(),1):
   if not line.startswith('| ['):continue
   for k,g in enumerate(re.findall(r'\[\x60([^\x60]+)\x60\]\(([^ )]+\.lean)#L(\d+)\)',line)):
    check,txt=test(g,m)
    c[k,check]+=1
    if check!='match':bad.append((str(m.relative_to(d)),i,g,txt[:90]))
    elif k==0: paths.append((str((m.parent/g[1]).resolve()),g[2]))
 print(n,len(mds),c,'repeated source locs',len(paths)-len(set(paths)),bad[:7])
