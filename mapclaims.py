"""Resolve paper manifests and compare proof-free Challenge headers by static source inspection."""
from scan import *
from collections import Counter,defaultdict
from functools import lru_cache
import csv
root=Path(sys.argv[1]).resolve(); out=Path(sys.argv[2]);out.mkdir(exist_ok=True); notes=root/'notes'
cmd=re.compile(r"(?m)^(?:(?:private |protected |public |noncomputable |meta |unsafe |local |scoped |nonrec |@\[.*?\]\s+)*)(namespace|section|mutual|end|instance|theorem|lemma|def|abbrev|opaque|class|structure|inductive|alias)\b[ \t]*([^\s:({\[]*)")
def lexical(s):
 # Keep string literals for challenge header comparisons. Replace nested comments only.
 b=s.encode();i=0;parts=[]
 while m:=TOKEN.search(b,i):
  parts.append(b[i:m.start()]);i=m.end()
  if m[0]==b'/-':
   z=1
   while z and (t:=NEST.search(b,i)):
    z+=1 if t[0]==b'/-' else -1;i=t.end()
  parts.append((b' '+b'\n'*b.count(b'\n',m.start(),i)) if m[0][:2] in [b'/-',b'--'] else m[0])
 parts.append(b[i:]);return b''.join(parts).decode()
def readsrc(p):
 s=lexical(p.read_text()); stack=[];last=0;line=1
 for t in cmd.finditer(s):
  typ,name=t.groups();line+=s.count('\n',last,t.start()); last=t.start()
  if typ in ('namespace','section','mutual'):
   stack.extend((part,typ) for part in name.split('.'));continue
  if typ=='end':
   if not stack:continue
   a=stack.pop()
   if name and name!=a[0] and name.endswith('.'+a[0]):
    suffix=a[0]
    while stack and suffix!=name and name.endswith('.'+suffix):
     suffix=stack.pop()[0]+'.'+suffix
   continue
  ns='.'.join(a for a,b in stack if b=='namespace')
  full=(ns+'.' if ns else '')+name if not name.startswith('_root_.') else name[7:]
  if typ not in ('theorem','lemma','alias'):hdr=''
  else:hdr=' '.join(s[t.end():t.end()+16000].split(':=',1)[0].split())
  yield full,typ,line,hdr
def chal(i):
 folder=next(notes.glob('%06d-*'%i))/'lean'
 ps=sorted((folder/'Challenge').glob('*.lean')) if (folder/'Challenge').exists() else [folder/'Challenge.lean']
 defs=defaultdict(list)
 for p in folder.rglob('*.lean'):
  if p in ps:continue
  if 'theorem ' not in p.read_text():continue
  for a,k,l,h in readsrc(p):
   if k in ('theorem','lemma'):defs[a].append((p,l,h))
 status=Counter();miss=[]
 for p in ps:
  for a,k,l,h in readsrc(p):
   if k not in ('theorem','lemma'):continue
   if any(t==h for _,_,t in defs[a]):status['same']+=1
   else:
    status['changed' if a in defs and defs[a] else 'not found']+=1
    miss.append((a,str(p.relative_to(root)),l,h[:120],[(str(f.relative_to(root)),z,b[:120]) for f,z,b in defs[a]]))
 print('Challenge',i,status, 'first discrepancies',miss[:2],flush=True)
 (out/('challenge%d.json'%i)).write_text(json.dumps(miss,ensure_ascii=False,indent=2))
for i in [5,16]:chal(i)
# Reconcile declared modules, theorem names and their proposition names, following project dependencies.
projects={p.parent.parent.name[7:]:p for p in notes.glob('*/lean/project.json')}
projects.update({p.parent.name:p for p in notes.glob('000017-*/lean/*/project.json')})
cfg={n:json.loads(p.read_text()) for n,p in projects.items()}
@lru_cache(None)
def deps(n):
 seen=set(); queue=[n]
 while queue:
  z=queue.pop()
  if z not in seen:seen.add(z);queue.extend(cfg[z]['needs'])
 return seen
index=defaultdict(list);files=defaultdict(set);smods=defaultdict(dict)
for n,p in projects.items():
 for q in p.parent.rglob('*.lean'):
  mod='.'.join(q.relative_to(p.parent).with_suffix('').parts)
  files[n].add(mod)
  for a,k,l,h in readsrc(q):
   index[a].append((n,mod,k,l,h if k in ('theorem','lemma') else ''))
   if k in ('def','abbrev','structure','class','inductive'):smods[n,mod][a]=(q,l)
rows=[];bad=[];summary=Counter();mods=[]
for n,p in sorted(projects.items(),key=lambda a:a[1]):
 if 'checks' not in cfg[n]:continue
 for gid,g in cfg[n]['checks'].items():
  for mod in g['modules']+g['statements']:
   if not any(mod in files[x] for x in deps(n)):mods.append((n,gid,mod))
  for key in ['theorems','steps']:
   for t in g[key]:
    found=[r for r in index[t] if r[0] in deps(n) and r[2] in ('theorem','lemma','instance')]
    st='';locator='';a=''
    if not found and t.endswith('.efficient'):
     target=t.removesuffix('.efficient')
     for lab,mod,k,line,h in index[target]:
      if lab not in deps(n):continue
      q=projects[lab].parent/(mod.replace('.','/')+'.lean')
      ls=q.read_text().splitlines()
      if '@[efficient]' in ls[line-1] or any(w.startswith('efficient '+target.split('.')[-1]+' ') for w in ls):
       found.append((lab,mod,'generated',line,''))
    if not found: status='No exact declaration match'
    elif len(found)>1:status='Multiple declarations'
    else:
     lab,mod,k,line,h=found[0];locator=str((projects[lab].parent/(mod.replace('.','/')+'.lean')).relative_to(root))+'#L'+str(line)
     if key=='steps':status='Generated step site' if k=='generated' else 'Named supporting step'
     else:
      a=h.removeprefix(':').strip().strip('()').split(' where ')[0].split('.{')[0]
      hits=[(fq,q,l) for sm in g['statements'] for fq,(q,l) in smods[n,sm].items() if fq==a or fq.endswith('.'+a)]
      tight=[r for r in hits if r[0]==t.rsplit('.',1)[0]+'.'+a or r[0]==a]
      if len(tight)==1:hits=tight
      if len(hits)==1:
       fq,q,l=hits[0];st=str(q.relative_to(root))+'#L'+str(l);status='Named proposition located'
      else:status='Proposition needs review'
    r=[p.parent.parent.name[:6],gid,key,t,locator,st,status,a]
    rows.append(r);summary[key,status]+=1
    if status not in ('Named supporting step','Generated step site','Named proposition located'):bad.append(r)
print('unresolved module references',len(mods),mods[:5])
print('declarations',summary,flush=True)
for kind,ls in [('all',rows),('review',bad)]:
 with (out/('map-'+kind+'.tsv')).open('w') as f:
  w=csv.writer(f,delimiter='\t');w.writerow(['Note','Group','Role','Name','Declaration','Statement','Source match','Type']);w.writerows(ls)
