"""Exact checks for Stream.lean and the read-count substitution. Python 3.10+."""
from itertools import product

# Register arguments and program counters match StreamAudit.lookup.
PROGRAM = [
    ('length',0), ('const',1,1), ('sub',3,0,2), ('jz',3,12), ('input',4,2),
    ('jz',4,10), ('draw',5), ('sub',5,5,2), ('jz',5,10), ('jz',6,6),
    ('add',2,2,1), ('jz',6,2), ('draw',5), ('sub',5,5,0), ('print',5)
]

def encode(table,d=0):
    if len(table)==1:
        return [d+table[0]]
    m=len(table)//2
    return encode(table[:m],d+1)+[d]+encode(table[m:],d+1)

def run(x,r):
    n=len(x)
    word=(n+1).bit_length()
    mask=(1<<word)-1
    g=[0]*7
    pc=draws=steps=0
    inputs=[]
    out=[]
    while pc<len(PROGRAM):
        steps+=1
        assert steps <= 8*(1<<n)+5*n-1
        op,a,*more=PROGRAM[pc]
        pc+=1
        if op=='length': g[a]=n&mask
        elif op=='const': g[a]=more[0]&mask
        elif op=='sub': g[a]=(g[more[0]]-g[more[1]])&mask
        elif op=='add': g[a]=(g[more[0]]+g[more[1]])&mask
        elif op=='jz':
            if not g[a]: pc=more[0]
        elif op=='input':
            i=g[more[0]]
            inputs.append(i)
            g[a]=x[i] if i<n else 0
        elif op=='draw':
            assert draws<len(r)
            g[a]=r[draws]&mask
            draws+=1
        elif op=='print':
            out.append(g[a])
        else: raise ValueError(op)
    assert inputs==list(range(n))
    return out,steps,draws

def check(n,table):
    r=encode(table)
    assert len(r)==2**(n+1)-1
    hi=0
    for i,x in enumerate(product((0,1),repeat=n)):
        out,steps,draws=run(x,r)
        assert out==[table[i]] and draws==2*i+1
        assert steps==7+6*n+8*i-sum(x)
        hi=max(hi,steps)
    assert hi==8*(1<<n)+5*n-1
    return hi

def truth_table(N):
    # F2 and F2[t]/(t²+t+1), first coordinate in the power basis.
    def mul(a,b):
        c=0
        for j in range(N):
            if (b>>j)&1: c^=a<<j
        if N==2 and c&4: c^=7
        return c
    for x in product((0,1),repeat=5*N):
        t=1
        for block in range(5):
            t=mul(t,sum(x[block*N+i]<<i for i in range(N)))
        yield t&1

def arithmetic():
    target=sum(args[1] if op=='jz' else 0 if op=='print' else args[0] for op,*args in PROGRAM)
    m=len(PROGRAM)+target+1
    a=3*m
    assert (m,a)==(86,258)
    n=5*(1<<1024)
    w=(n+1).bit_length()
    S=a*w+(a*(n+1)-1).bit_length()
    assert n+1 < (1<<w) and S==266001
    assert a*(n+1)*(1<<(w*a)) <= 1<<S
    assert S*(1<<1008) < n < S*(1<<1009)
    print(f'Non-enumerated n=5*2^1024: m={m}, a={a}, w={w}, S={S}, 2^1008 < n/S < 2^1009')

if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    for n in range(4):
        count=0
        for table in product((0,1),repeat=2**n):
            check(n,table)
            count+=1
        print(f'n={n}: all {count} Boolean functions and all {2**n} inputs passed')
    for N in (1,2):
        n=5*N
        hi=check(n,list(truth_table(N)))
        print(f'Product n={n}: all {2**n} inputs, reads={n}, max steps={hi}, max draws={2**(n+1)-1}')
    arithmetic()
