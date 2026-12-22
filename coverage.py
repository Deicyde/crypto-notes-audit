"""Generate per-project coverage and trace import paths from check groups to claims."""
from scan import *
import csv
from collections import Counter, defaultdict
from functools import lru_cache
w=Path(__file__).resolve().parent
r=w/'results'
n=w/'source/notes'
projects={p.parent.parent.name[7:]:p for p in n.glob('*/lean/project.json')}
projects.update({p.parent.name:p for p in n.glob('000017-*/lean/*/project.json')})
cfg={k:json.loads(p.read_text()) for k,p in projects.items()}
pk={p.parent.parent.name[:6]:k for k,p in projects.items() if cfg[k].get('checks')}
@lru_cache(None)
def needs(k):
 seen=set();q=[k]
 while q:
  a=q.pop()
  if a not in seen:seen.add(a);q.extend(cfg[a]['needs'])
 return seen
modules=defaultdict(dict);locs={};files={}
for k,p in projects.items():
 for f in p.parent.rglob('*.lean'):
  m='.'.join(f.relative_to(p.parent).with_suffix('').parts)
  modules[m][k]=f;locs[str(f.relative_to(w/'source'))]=(k,m);files[k,m]=f
print(len(files),'source paths,',len(modules),'module names')
@lru_cache(None)
def imports(k,m):
 s=strip(files[k,m].read_bytes()).decode()
 return re.findall(r"(?m)^\s*(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([\w.']+)",s)
unresolved=set();boundary=set()
def walk(k,roots,trusted):
 allowed=needs(k);seen=set();q=[]
 for m in roots:
  choices=set(modules[m])&allowed
  if len(choices)==1:q.append((next(iter(choices)),m))
  else:unresolved.add((k,k,m,'entry module ambiguous or missing'))
 while q:
  owner,m=q.pop()
  if (owner,m) in seen:continue
  seen.add((owner,m))
  if (owner,m) not in files:
   unresolved.add((k,owner,m,'absent entry'));continue
  if trusted and not cfg[owner].get('library') and not any(m==p or m.startswith(p+'.') for p in cfg[owner].get('trusted',[])):boundary.add((k,owner,m))
  for imp in imports(owner,m):
   if imp.split('.')[0] in ['Init','Std','Lean','Mathlib','Batteries','Qq','Aesop','Plausible','ProofWidgets','ImportGraph','LeanSearchClient']:continue
   choices=set(modules.get(imp,{}))&allowed
   if len(choices)!=1:unresolved.add((k,owner,m,imp));continue
   q.append((next(iter(choices)),imp))
 return seen
closures={};info={};mismatch=[]
for i,k in sorted(pk.items()):
 spec=set();proof=set();trusted=cfg[k]['trusted']
 for g,group in cfg[k]['checks'].items():
  st=walk(k,group['statements'],True);pr=walk(k,group['modules'],False)
  spec.update(st);proof.update(pr);closures[i,g]=pr
 for m in trusted:
  if not any(o==k and (u==m or u.startswith(m+'.')) for o,u in files):unresolved.add((k,k,m,'missing trusted file'))
 info[i]=[len(cfg[k]['checks']),len(trusted),len(spec),len(proof)]
entries=Counter()
for row in csv.DictReader((r/'map-all.tsv').open(),delimiter='\t'):
 i=row['Note'];entries[i,row['Role']]+=1
 if locs[row['Declaration'].split('#L')[0]] not in closures[i,row['Group']]:mismatch.append((i,row['Name'],row['Declaration']))
print('paper groups',len(closures),'declared trusted prefixes',sum(x[1] for x in info.values()))
print('unresolved project imports',len(unresolved),sorted(unresolved)[:5])
print('statement imports outside trusted prefixes or libraries',len(boundary),sorted(boundary)[:6])
print('unreachable declaration sites',len(mismatch),mismatch[:6])
(r/'import-review.json').write_text(json.dumps(dict(unresolved=sorted(unresolved),boundary=sorted(boundary),unreachable=mismatch),indent=1))
counts,_,lines,*_=json.loads((r/'stats.json').read_text());built=(w/'rebuild/built.txt').read_text().splitlines()
assert len(pk)==204
markers=[r'not formalized',r'not (?:checked|proved|stated) as printed',r'^#+[^\n]*\bdiffer(?:s|ences?)?\b']
stats=Counter();lock=Counter()
for row in csv.DictReader((w/'claim-review.csv').open()):lock[row['directory'][:6]]+=int(row['lock'])
with (r/'coverage.tsv').open('w') as f:
 out=csv.writer(f,delimiter='\t');out.writerow(['Note or directory','Source directory','Tracked Lean files','Tracked Lean lines','Archived Lean entries','Paper groups','Listed trusted prefixes','Statement import closure','Proof import closure','Named paper entries','Supporting steps','Applied lock rows','Build subset (modules)','README not formalized (lines)','README as printed exception (lines)','README differences headings (lines)'])
 for folder in sorted(counts):
  i=folder[:6];ind=[]
  if i in pk:
   body=projects[pk[i]].with_name('README.md').read_text().splitlines()
   for j,pat in enumerate(markers):
    nums=[str(t) for t,x in enumerate(body,1) if re.search(pat,x,re.I)]
    stats[j]+=int(bool(nums));ind.append(','.join(nums))
  out.writerow([i,folder,counts[folder],lines[folder],json.loads((r/'extra.json').read_text())[0]['tar/']['files'] if i=='000002' else 0,*info.get(i,['']*4),*( [entries[i,'theorems'],entries[i,'steps']] if i in pk else ['','']),lock.get(i,''),len(built) if i=='000014' else 0,*(ind or ['','',''])])
print('README marker counts',stats)
