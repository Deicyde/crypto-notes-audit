"""Small independent checks of the clean-automata reduction. Python 3.10+."""
from itertools import product
from functools import lru_cache
from collections import Counter

def encode(k,s,l,start,accepting,edges):
    return (k,s,l,start,len(accepting),*accepting,*(z for e in edges for z in e))

def parse(x):
    assert len(x)>=2 and all(0<=i<len(x) for i in x)
    if len(x)<5:
        return None
    k,s,l,start,c = x[:5]
    if 5+c>len(x) or (len(x)-5-c)%3:
        return None
    return k,s,l,start,x[5:5+c],tuple(x[i:i+3] for i in range(5+c,len(x),3))

def clean(x):
    n = len(x)
    def pad(core):
        k,s,l,start,A,E = core
        loops = [(i if i<s else 0,l+i,i if i<s else 0) for i in range(n)]
        return encode(k,s,l+n,start,A,[*E,*loops])
    def fixed(yes):
        return pad((1,2,1,0,[0],[(0,0,0 if yes else 1)]))
    data = parse(x)
    if data is None:
        return fixed(False)
    k,s,l,start,A,E = data
    if not k or start>=s:
        return fixed(False)
    accepting = list(dict.fromkeys(i for i in A if i<s))
    names, edges = {}, {}
    for i,a,j in E:
        if i>=s or j>=s or a>=l or edges.get((i,a),j)!=j:
            return fixed(False)
        names.setdefault(a,len(names))
        edges[i,a] = j
    if k>=s or len(accepting) in (0,s) or not names:
        return fixed(True)
    return pad((k,s,len(names),start,accepting,[(i,names[a],j) for (i,a),j in edges.items()]))

def minimum(s,l,start,A,step):
    # Distinguish reachable states by successively longer continuation words.
    reach = {start}
    while True:
        more = {step[i*l+a] for i in reach for a in range(l)}-reach
        if not more:
            break
        reach |= more
    label = {i:int(i in A) for i in reach}
    while True:
        classes = {}
        new = {i:classes.setdefault((label[i],)+(tuple(label[step[i*l+a]] for a in range(l))),len(classes))
               for i in reach}
        if len(classes)==len(set(label.values())):
            return len(classes)
        label = new

@lru_cache(None)
def completions(s,l,start,A,E,padding):
    # All completions of the old alphabet. The fresh letters are identities.
    # Any accepting completion with other choices restricts to an old one.
    w = l+padding
    best = None
    for word in product(range(s),repeat=s*l):
        def transition(i,a):
            return word[i*l+a] if a<l else i
        if not all(transition(i,a)==j for i,a,j in E):
            continue
        step = tuple(transition(i,a) for i in range(s) for a in range(w))
        size = minimum(s,l,start,A,word)
        if minimum(s,w,start,A,step)!=size:
            raise AssertionError("identity padding changed state count")
        # Track the minimum without short-circuiting at the decision threshold.
        best = size if best is None else min(best,size)
    return best

def reference(x):
    data = parse(x)
    if data is None:
        return False
    k,s,l,start,A,E = data
    if k==0 or start>=s or any(i>=s or j>=s or a>=l for i,a,j in E):
        return False
    if not E:
        return True  # self-loops give a language determined by the start alone
    best = completions(s,l,start,tuple(i for i in range(s) if i in A),E,0)
    return best is not None and best<=k

def check(x,counts):
    n = len(x)
    out = clean(x)
    assert 3*n<=len(out)<=4*n+9
    k,s,l,start,A,E = parse(out)
    assert 1<=k<s and 0<len(A)<s and len(set(A))==len(A) and max(A)<s
    assert start<s and all(i<s and j<s and a<l for i,a,j in E)
    assert {i for i,a,j in E}==set(range(s)) and {a for i,a,j in E}==set(range(l))
    assert len({(i,a) for i,a,j in E})==len(E)<s*l
    assert all(i==j and a==l-n+b for b,(i,a,j) in enumerate(E[-n:]))
    best = completions(s,l-n,start,A,E,n)
    assert best is not None
    ans = reference(x)
    assert ans==(best<=k),x
    counts[ans] += 1

def main():
    short = Counter()
    for n in range(2,7):
        for x in product(range(n),repeat=n):
            check(x,short)
    print(f"all raw inputs of lengths 2..6: {sum(short.values())}, yes={short[True]}, no={short[False]}")
    cases = Counter()
    for s,l in ((1,1),(2,1),(2,2),(3,1)):
        for data in product(range(-1,s),repeat=s*l):
            edges = [(i//l,i%l,target) for i,target in enumerate(data) if target>=0]
            for mask in range(1<<s):
                ids = [i for i in range(s) if mask>>i&1]
                for start,k in product(range(s),range(1,s+1)):
                    for acc in (ids, [s,*ids,s], [*ids,*ids]):
                        x = encode(k,s,l,start,acc,edges)
                        check(x,cases)
                        if edges:
                            check(encode(k,s,l,start,acc,edges+edges[:1]),cases)
        for bad in [[(0,l,0)], [(s,0,0)], [(0,0,s)], [(0,0,0),(0,0,1)]]:
            check(encode(1,s,l,0,[0],bad),cases)
    print(f"structured cases with repetitions: {sum(cases.values())}, yes={cases[True]}, no={cases[False]}")
    witness = (1,1,1,0,1,1)
    print("finding 19: original answer",reference(witness),"; image",clean(witness))
    print("all images meet the clean promise; all answers match")

if __name__=="__main__":
    main()
