"""Static name reconciliation. Wildcard witness entries are not expanded by the parser.
Lock rows not named directly are reported separately from matches, including
extra bound theorem names identified from basis.txt. Digests are not recomputed.
"""
from pathlib import Path
from collections import Counter,defaultdict
import re, json, csv
root=Path(__file__).parent/'source'/'notes'
def lines(f):
 if not f.is_file(): return
 for l in f.read_text().splitlines():
  line,_,why=l.partition(' -- ')
  if line.split() and not line.startswith('#'): yield line.split(),why
def lean(f):
 text=f.read_text()
 text=re.sub(r'/-.*?-/|--[^\n]*','',text,flags=re.S)
 ns=[]
 for line in text.splitlines():
  if m:=re.match(r'^(namespace|(?:noncomputable )?section)(?:\s+(\S+))?\s*$',line):
   ns.append(m.group(2) if m.group(1)=='namespace' else '')
  elif re.match(r'^end(?:\s|$)',line):
   if ns: ns.pop()
  elif m:=re.match(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable |public |protected )*(theorem|lemma|def)\s+([^\s:]+)(.*)$',line):
   if m[1]=='def' and not re.match(r'\s*:\s*Prop\b',m[3]): continue
   yield ('.'.join(x for x in [*ns,m[2]] if x), m[1])
def sourcefile(d,sources,module):
 for src in sources:
  path=d/src/(module.replace('.','/')+'.lean')
  if path.is_file(): return path
def inspect(f):
 d=f.parent
 locks=[r[1] for r,q in lines(f)]
 assert len(locks)==len(set(locks))
 assert all(re.fullmatch('[0-9a-f]{64}',r[0]) and len(r)==2 for r,q in lines(f))
 lock=set(locks)
 active=[''];src=defaultdict(lambda:['.']);nms={k:[] for k in ['claim','witness']};all_tops=[];ch=[];wc=[];mis=[];challenge_names=set()
 for r,why in lines(d/'claims.txt'):
  if r[0]=='part':
   active=r[1].split(',')
   for p in active: src[p]=[s.replace('%',p) for s in r[3:]] or [p,'.']
  if r[0]=='source':
   for p in active: src[p].extend(r[1:])
  if r[0] not in nms:continue
  for p in active:
   mod=r[1].replace('%',p)
   prefix=p+':' if p else ''
   for term in r[2:]:
    t=term.replace('%',p)
    if t.startswith('='):
     task=t[1:];path=sourcefile(d,src[p],task);assert path, (d,src[p],task)
     files=[path]
     if task=='Challenge' and d.parent.name.startswith('000005'): files.extend(path.with_suffix('').glob('*.lean'))
     items=[prefix+name for ff in files for name,kind in lean(ff)]
     nms[r[0]].extend(items)
     ch.append((task,len(items))); challenge_names.update(items)
    elif t=='*':
     assert r[0]=='witness'
     path=sourcefile(d,src[p],mod)
     if path is None:mis.append((p,mod))
     wc.append((p,mod))
    else:
     nms[r[0]].append(prefix+t)
     all_tops.append((prefix+t,mod))
 shown={why.strip().split(':')[0] for r,why in lines(d/'basis.txt') if r[0]=='shown'}
 requested=set(nms['claim']+nms['witness'])
 extra={n for n in lock-requested if n.split(':')[-1] in shown}
 tops=[]
 for t in d.rglob('TOPS.txt') if d.parent.name[:6] in {'000001','000013'} and d.name=='lean' else []:
  if 'check' in t.parts or 'controls' in t.parts or 'Control' in t.parts: continue
  for r,q in lines(t):
   if len(r)>=2:tops.append((r[0],r[1]))
 all_tops=[(k.split(':')[-1],md) for k,md in all_tops]
 ret=dict(directory=str(d.relative_to(root)),lock=len(lock),claim_names=len(set(nms['claim'])),named_witnesses=len(set(nms['witness'])),duplicated=len(nms['claim']+nms['witness'])-len(requested),extra=len(extra),missing=len(requested-lock),remaining_lock_rows=len(lock-requested-extra),challenge=len(challenge_names),wildcards=len(wc),unknown_paths=len(mis),tops=len(tops),tops_names_no_explicit_match=len(set(tops)-set(all_tops)),explicit_names_no_top_match=len(set(all_tops)-set(tops)) if tops else 0)
 print(ret['directory'],ret['lock'],ret['missing'],len(mis))
 if mis or requested-lock or (lock-requested-extra and not wc): print('notfound',mis[:4], 'req-lock',sorted(requested-lock)[:6],'lock-req',sorted(lock-requested-extra)[:6])
 if tops and set(tops)!=set(all_tops): print('tops',list(set(tops)-set(all_tops))[:3],'other',list(set(all_tops)-set(tops))[:3])
 return ret
rows=[]
for d in sorted(root.glob('000*')):
 if int(d.name[:6]) not in [*range(1,14),15,16,222]:continue
 for f in sorted(d.rglob('claims.lock')):rows.append(inspect(f))
with (root.parent.parent/'claim-review.csv').open('w') as out:
 w=csv.DictWriter(out,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
