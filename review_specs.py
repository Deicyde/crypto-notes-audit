"""Static checks on all named proposition bodies. Supply the checkout and the mapclaims output directory."""
from scan import *
from collections import defaultdict, Counter
from functools import lru_cache
import csv
root=Path(sys.argv[1]).resolve(); out=Path(sys.argv[2])
@lru_cache(maxsize=12)
def getlines(f):return strip((root/f).read_bytes()).decode().splitlines()
bydir=Counter();total=Counter(); flagged=[]
with (out/'map-all.tsv').open() as fp:
 for r in csv.DictReader(fp,delimiter='\t'):
  if r['Role']!='theorems':continue
  f,i=r['Statement'].split('#L'); i=int(i)
  ls=getlines(f)
  s=[ls[i-1]]
  for w in ls[i:]:
   if re.match(r'^(?:end\b|section\b|namespace\b|variable\b|open\b|(?:@\[[^\n]*\]\s+)?(?:(?:noncomputable|private|protected|local|scoped)\s+)*(?:def|structure|abbrev|inductive|lemma|theorem|notation|class)\b)',w):break
   s.append(w)
  x=' '.join(' '.join(s).split()); nid=r['Note'];total['statements']+=1
  reasons=[]
  if re.search(r':\s*Prop\s*:=\s*(?:True|False)\s*$',x):reasons.append('literal')
  if re.search(r'(?:→|↔|∧|∨)\s*(?:True|False)\s*$',x):reasons.append('literal tail')
  if re.search(r'(?:→|↔|∧|∨|:=)\s*([\w.]+)\s*(?:=|≠|<|>|↔)\s*\1\s*$',x):reasons.append('self relation')
  if re.search(r'\b(?:sorryAx|sorry|admit)\b',x):reasons.append('placeholder spelling')
  if not re.search(r'Prop\b',x):reasons.append('no Prop keyword')
  # First term after a quantifier. An occurrence elsewhere can hide an unused binder.
  for m in re.finditer(r'[∃∀]\s*[(\{]?\s*([a-zA-Zα-ωΑ-Ω][\w\'₀-₉]*)(?=[\s:,\)∈])',x):
   v=m[1]
   if not re.search(r"(?<![\w'])"+re.escape(v)+r"(?![\w'])",x[m.end():]):reasons.append('possibly unused binder '+v)
  for name in set(reasons):
   total[name.split(' binder')[0]]+=1;flagged.append((nid,r['Statement'],name))
  bydir[nid]+=1
print(total,len(bydir));(out/'focus.json').write_text(json.dumps(flagged,ensure_ascii=False,indent=1))
print([r for r in flagged if '000139'<=r[0]<='000220'][:15])
docs=next((root/'notes').glob('000014-*')); std=docs/'lean/Standards'
counts=Counter(); problems=[]; details=[]
for p in sorted(std.glob('*/clauses.tsv')):
 doc=p.parent.name
 recorded=defaultdict(set);rows=list(csv.DictReader(p.open(),delimiter='\t'))
 for r in rows:recorded[r['clause']].add(r['kind'])
 expected={l.split('\t')[0] for l in (p.parent/'outline.tsv').read_text().splitlines() if l.strip() and not l.startswith('#')}
 if set(recorded)!=expected:problems.append(doc)
 files=sum(([*d.glob(doc+'.lean'),*(d/doc).rglob('*.lean')] for d in [std,docs/'theorems/Theorems']),[])
 src='\n'.join(f.read_text() for f in files)
 last={n.split('.')[-1] for n in re.findall(r'\btheorem (\S+)',src)}
 names={n for r in rows if r['kind']=='proved' for n in r['leanNames'].split() if n.split('.')[-1] in last}
 ct=sum('omitted'in a and bool(a&{'defined','proved'}) for a in recorded.values())
 counts.update({'documents':1,'pairs':len(recorded),'theorem_table':len(names),'mixed':ct,'any_omission':sum('omitted' in a for a in recorded.values())})
 details.append((doc,len(recorded),len(names),ct))
 if doc=='Fips186':print(doc,'reproduced count',len(names),'contains',sorted(names&{'candidate','Example.start'}))
print(counts,'IDs discrepancies',problems)
(out/'standards.json').write_text(json.dumps(dict(counts=counts,bad_ids=problems,per_document=details)))
