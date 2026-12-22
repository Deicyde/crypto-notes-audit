import json,re,pathlib,collections
from collections import Counter
here=pathlib.Path(__file__).resolve().parent
out=here/'results'
notes=here/'source/notes'
warnings=Counter();flags=Counter();counts=Counter();wpaths=[];fpaths=[]
wanted={};dirs={}
for p in sorted(notes.glob('*/lean/project.json')):
 n=p.parts[-3];dirs[n]=p.parent
 cfg=json.loads(p.read_text())
 for k,g in cfg['checks'].items():
  for typ in ['theorems','steps']:
   for t in g[typ]:
    wanted.setdefault((n,t.split('.')[-1]),[]).append((t,typ,k))
names={};files=Counter();byt=Counter();loc=Counter();thm=Counter();sections=Counter()
for line in (out/'inventory.jsonl').open():
 rel,b,l,c,h,f,ds=json.loads(line);n=rel.split('/')[1] if rel.startswith('notes/')else 'tools';files[n]+=1;byt[n]+=b;loc[n]+=l;counts.update(c);thm[n]+=c.get('theorem',0)+c.get('lemma',0)
 for a,t in h:warnings[t]+=1;wpaths.append((rel,a,t))
 for a,t in f:flags[t.split(':')[0]]+=1;fpaths.append((rel,a,t))
 if n in dirs:
  for kind,name,li in ds:
   if kind in ('theorem','lemma','def','abbrev','opaque'):
    k=(n,name.split('.')[-1])
    if k in wanted:names.setdefault(k,[]).append([rel,li,kind,name])
print('Totals',sum(files.values()),sum(byt.values()),sum(loc.values()),counts,warnings,flags)
print('missing',[(k,v) for k,v in wanted.items() if k not in names][:12],sum(1 for k in wanted if k not in names))
print('uncertain',sum(len(v) for k,v in wanted.items() if len(names.get(k,[]))>1))
print('flags by descr',Counter(t for p,i,t in fpaths).most_common(25))
for label,rows in [('warnings',wpaths),('flags',fpaths)]:
 with (out/(label+'.txt')).open('w') as f:
  for r in rows:print(*r,sep=':',file=f)
(out/'stats.json').write_text(json.dumps([files,byt,loc,thm,counts]))
(out/'claims.json').write_text(json.dumps([[k,v,names.get(k,[])]for k,v in wanted.items()]))
