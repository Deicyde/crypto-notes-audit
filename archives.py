"""Inspect Lean members of tracked tar archives without extracting them, and Lean templates."""
import tarfile
from scan import *
from collections import Counter
root=Path(sys.argv[1]).resolve(); out=Path(sys.argv[2]);out.mkdir(exist_ok=True)
paths=subprocess.check_output(['git','-C',str(root),'ls-files','-z']).decode().strip('\0').split('\0')
buckets=collections.defaultdict(Counter);hits=[];found=set();narch=0; aroles=Counter()
def check(k,label,raw):
 s=strip(raw)
 h=list(WARN.finditer(s));stats=buckets[k]
 stats['files']+=1;stats['lines']+=raw.count(b'\n')+int(bool(raw) and raw[-1]!=10)
 stats['bytes']+=len(raw)
 stats.update(d[1].decode() for d in DECL.finditer(s))
 for m in h:hits.append([label,s.count(b'\n',0,m.start())+1,m[0].decode()])
for r in paths:
 if r.endswith(('.tar.xz','.tar.gz','.tgz','.tar')):
  with tarfile.open(root/r,mode='r|*') as t:
   narch+=1
   for a in t:
    if not a.isfile():continue
    if a.name.endswith(('.lean','.lean.in','.lean.txt')):
     assert a.size<40000000
     check('tar/'+a.name.split('.lean')[-1],r+'!'+a.name,t.extractfile(a).read())
     found.add(r);aroles[r.split('/')[1]]+=1
 elif re.search(r'\.lean\.[^/]+$',r):
  check('loose '+r.rsplit('.',1)[-1],r,(root/r).read_bytes())
print('Tar archives',narch,'containing Lean',len(found),aroles)
print('files',dict(buckets));print('warnings',len(hits),Counter(x[2]for x in hits))
(out/'extra.json').write_text(json.dumps([buckets,hits,sorted(found)],indent=2))
