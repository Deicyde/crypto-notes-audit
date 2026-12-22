from pathlib import Path
from collections import Counter
import re,json
root=Path(__file__).parent/'source'/'notes'
def directory(i):return next(root.glob('%06d*'%i))
def clean(f):
 s=f.read_text()
 return re.sub(r'/-.*?-/|--[^\n]*','',s,flags=re.S)
def decls(f,kind):
 stack=[]
 for line in re.sub(r':\n[ \t]+(Challenge\.|Claim\.)',r': \1',clean(f)).splitlines():
  if m:=re.match(r'^(namespace|(?:noncomputable )?section)(?:\s+(\S+))?\s*$',line):
   stack.append(m.group(2) if m.group(1)=='namespace' else '')
  elif re.match(r'^end(?:\s|$)',line):
   if stack:stack.pop()
  elif m:=re.match(r'^'+kind+r'\s+([^\s:]+)\s*:\s*([^\s:]+)\s*:=',line):
   yield '.'.join(x for x in [*stack,m[1]] if x), m[2]
for i in (3,4,40,6,7,8,9,11):
 d=directory(4 if i==40 else i)/'lean'
 if i==7:d/= 'common'
 if i==8:d/='Selection'
 if i==40:d=d.parent/'lean-rust'/'Rust'
 chall=[d/'Challenge.lean']; sol=[d/'Solution.lean']
 if i==7:chall += [d/'Pins.lean',d/'PinsWork.lean'];sol+=[d/'SolutionWork.lean']
 if i==40:
  chall+=list((d/'Challenge').glob('*.lean'));sol+=list((d/'Solution').glob('*.lean'))
 ps={n for f in chall for n,t in decls(f,'def') if t=='Prop'}
 th={n:t for f in sol for n,t in decls(f,'theorem')}
 ok=[]
 for name in ps:
  predicted=re.sub(r'(^|\.)(Challenge|Claim)\.',lambda m:m[1]+('Proved.' if i==7 else 'Solution.'),name)
  typ=th.get(predicted)
  if typ and (typ==name or name.endswith('.'+typ)):ok.append(name)
 print(i,len(ps),len(ok),'needs manual comparison',list(ps-set(ok))[:9])
for i in (5,16):
 d=directory(i)/'lean'
 cs=[d/'Challenge.lean'] if i==16 else list((d/'Challenge').glob('*.lean'))
 sol=[d/'Sylvanite'/'Solution'/f.name for f in cs] if i==5 else list((d/'Proof').rglob('*.lean'))
 ref=[]
 for f in cs:
  ref+=[' '.join(m.split()) for m in re.findall(r'^theorem\s+(.+?)\s*:=\s*(?:by\s+)?sorry\b',clean(f),flags=re.S|re.M)]
 body=' '.join(' '.join(clean(f).split()) for f in sol)
 diff=[a.split()[0] for a in ref if 'theorem '+a+' :=' not in body]
 print(i,len(ref),len(diff),'unmatched textual headers',diff[:24])
d=directory(5); obj=json.loads((d/'lean'/'claims.json').read_text())
assert all(re.search(r'^theorem '+x['name'].split('.')[-1]+r'\b',(d/x['file']).read_text().splitlines()[x['line']-1]) for x in obj)
print('Note 5 JSON references verified',len(obj))
d=directory(2)/'proofs'
import tarfile
index={l.split()[1].removeprefix('NistP.'):l.split()[1] for l in (d/'statements.txt').read_text().splitlines()}
tally=Counter();names=[];files=set();examples=[];packed=set();linked=set();unmatched=[]
for md in sorted((d/'theorems').glob('*.md')):
 for line in md.read_text().splitlines():
  if not line.startswith(('| [','| \x60')):continue
  m=re.search(r'^\| \[?\x60([^\x60]+)\x60\]? ?\((?:\.\./)?([^ )]+\.lean)\) .* \| (\w+) \|$',line)
  if not m:examples.append(line[:72]);continue
  short,src,trust=m.groups()
  names.append(short)
  tally[trust]+=1;files.add(src)
  if line.startswith('| ['):linked.add(src)
  else:packed.add(src)
print(2,tally,'total rows',len(names),'unique names',len(set(names)),'statement rows',len(index),'unparsed',len(examples),examples[:2])
print('index-only',len(set(names)-set(index)),list(set(names)-set(index))[:3],'statements-only',len(set(index)-set(names)),list(set(index)-set(names))[:3])
print('linked',len(linked),'absent source files',sum(not (d/p).is_file() for p in linked))
members=set()
for a in (d/'generated').glob('*.tar.xz'):
 with tarfile.open(a,'r|xz') as tar:
  for h in tar:
   if h.isfile(): members.add(h.name.removeprefix('./'))
print('archived',len(packed),'absent source files',len(packed-members),list(packed-members)[:2], 'archive members',len(members))
