"""Static, non-elaborating inventory. Use Python 3.11+.
python3 scan.py PATH_TO_CHECKOUT DIRECTORY_FOR_RESULTS
Reads source as data. No project code is executed.
"""
from pathlib import Path
import hashlib,re,sys,subprocess,collections,json
from concurrent.futures import ProcessPoolExecutor
TOKEN=re.compile(rb"""--[^\n]*|/-|(?<![a-zA-Z0-9_'])'(?:\\.|[^\\'\n])'|(?<![a-zA-Z0-9_'])r(\#*)".*?"\1|"(?:[^"\\]++|\\.)*+" """.rstrip(),re.S)
NEST=re.compile(rb'/-|-/')
DECL=re.compile(rb"(?m)^[ \t]*(?:@\[[^\n]*?\][ \t]+)*(?:(?:noncomputable|private|protected|public|nonrec|unsafe|meta|partial|local|scoped)\s+)*(theorem|lemma|def|abbrev|opaque|axiom|structure|inductive|class)\s+([^\s:(\[{}]+)")
WARN=re.compile(rb"(?<![A-Za-z0-9_'.])(sorryAx|sorry|admit|axiom|native_decide|ofReduceBool|ofReduceNat|trustCompiler|skipKernelTC|unsafeCast|implemented_by|bv_decide)(?![A-Za-z0-9_'.])")
TRIV=re.compile(rb'(?m)(?::\s*Prop\s*:=\s*|:\s*)(True|False)\s*(?=$|:=|where\b)')
BAD=re.compile(r"(?<![\w.'])((?:[^\W\d_])[\w.']*)\s*(=|↔|≠|<|>)\s*\1(?=\s*(?:$|\)|∧|∨|→|↔|,|:=))")
def strip(s):
    i=0;parts=[]
    while m:=TOKEN.search(s,i):
        parts.append(s[i:m.start()]);i=m.end()
        if m[0]==b'/-':
            z=1
            while z and (t:=NEST.search(s,i)):
                z+=(1 if t[0]==b'/-' else -1);i=t.end()
        parts.append(b' '+b'\n'*s.count(b'\n',m.start(),i))
    parts.append(s[i:]);return b''.join(parts)
def chunkscan(batch):
    result=[]
    for root,rel,oid in batch:
        b=(Path(root)/rel).read_bytes()
        sha=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()
        if sha!=oid:raise ValueError(('tracked content mismatch',rel))
        s=strip(b);ds=list(DECL.finditer(s));c=collections.Counter()
        hits=[];names=[];off=0;line=1;flags=[]
        for t in WARN.finditer(s):
            hits.append([s.count(b'\n',0,t.start())+1,t[0].decode()])
        for t in TRIV.finditer(s):
            flags.append([s.count(b'\n',0,t.start())+1,'literal '+t[1].decode()])
        for j,d in enumerate(ds):
            kind=d[1].decode();name=d[2].decode(errors='replace').rstrip(';')
            line+=s.count(b'\n',off,d.start());off=d.start()
            c[kind]+=1;names.append([kind,name,line])
            end=ds[j+1].start() if j+1<len(ds) else len(s)
            if kind in ('theorem','lemma','def','abbrev','axiom'):
                spec=s[d.end():min(end,d.end()+12000)]
                if kind in ('theorem','lemma','axiom'):spec=spec.split(b':=',1)[0]
                elif b'Prop' in spec[:600]:
                    if b':=' in spec:spec=spec.split(b':=',1)[-1].split(b'\n\n',1)[0]
                else:continue
                for eq in BAD.finditer(spec.decode(errors='replace')):
                    flags.append([line,'same symbol: '+eq.group()[:120]])
        result.append([rel,len(b),b.count(b'\n')+int(bool(b) and b[-1]!=10),dict(c),hits,flags,names])
    return result
def main():
    root=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
    def git(*a):return subprocess.check_output(['git','-C',str(root),*a])
    head=git('rev-parse','HEAD').decode().strip()
    print(head,flush=True)
    if head!='a9d52cd52f439085d5bcb306a8c318cd258878e9':raise SystemExit('Use the audited commit')
    tasks=[]
    for row in git('ls-tree','-r','-z','HEAD').split(b'\x00'):
        if not row:continue
        hdr,rel=row.decode().split('\t',1)
        if rel.endswith('.lean'):
            assert hdr.startswith('100')
            tasks.append((str(root),rel,hdr.split()[-1]))
    with (out/'inventory.jsonl').open('w') as f,ProcessPoolExecutor(max_workers=5) as pool:
        todo=[tasks[i:i+40] for i in range(0,len(tasks),40)]
        for i,r in enumerate(pool.map(chunkscan,todo)):
            for line in r:f.write(json.dumps(line,ensure_ascii=False,separators=(',',':'))+'\n')
            if i%250==0:print(i*40+len(r),'of',len(tasks),flush=True)
    print('Verified and scanned',len(tasks),flush=True)
if __name__=='__main__':main()
