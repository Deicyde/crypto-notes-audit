"""Reconcile standardized claim-lock names with declarations emitted by Lean for the selected modules."""
from collections import Counter
import csv,re
from pathlib import Path
w=Path(__file__).resolve().parent
base=w/'source/notes/000014-standards'
decls={}
with (w/'rebuild/decls.tsv').open() as f:
 for line in f:
  p,kind,m=line.rstrip('\n').split('\t')
  decls[p]=kind
assert sum(k=='theorem' for k in decls.values())==22026
rest=Counter();missing=Counter()
with (w/'results/standards-locks.tsv').open('w') as out:
 t=csv.writer(out,delimiter='\t')
 t.writerow(['Lock path in note 14','Rows','Exact-name matches in compiled subset','Of which theorem declarations','Outside match'])
 for lock in sorted(base.rglob('claims.lock')):
  paths=[a.split() for a in lock.read_text().splitlines() if a.strip() and not a.startswith('#')]
  assert all(len(a)==2 and re.fullmatch('[a-f0-9]{64}',a[0]) for a in paths),str(lock)
  names=[a[1] for a in paths];assert len(set(names))==len(names)
  c=Counter(decls.get(a,'unmatched') for a in names);key=lock.relative_to(base).parts[0]
  rest[key,'rows']+=len(names);rest[key,'files']+=1;rest[key,'missing']+=c['unmatched'];rest[key,'theorems']+=c['theorem']
  if key=='lean':missing.update(a for a in names if a not in decls)
  t.writerow([lock.relative_to(base),len(names),len(names)-c['unmatched'],c['theorem'],c['unmatched']])
print('Standards locks',rest)
print('Nonmatches in main tree',sum(missing.values()),list(missing)[:5])
flags=[];tally=Counter()
for tab in sorted((base/'lean/Standards').glob('*/clauses.tsv')):
 doc=tab.parent.name
 files=sum(([*d.glob(doc+'.lean'),*(d/doc).rglob('*.lean')] for d in [base/'lean/Standards',base/'theorems/Theorems']),[])
 last={n.split('.')[-1] for n in re.findall(r'\btheorem (\S+)',''.join(f.read_text() for f in files))}
 rows=list(csv.DictReader(tab.open(),delimiter='\t'))
 names={n for r in rows if r['kind']=='proved' for n in r['leanNames'].split() if n.split('.')[-1] in last}
 for n in sorted(names):
  fq='Standards.'+doc+'.'+n
  kind=decls.get(fq,'unmatched');tally[kind]+=1
  if kind=='other':flags.append(fq)
print('Table names matched against compiled subset',tally)
print('Counted names with non-theorem kinds under the document namespace',flags[:20])
