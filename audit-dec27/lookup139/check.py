"""Finite checks of parser alignment and the singleton-position reduction."""
from collections import Counter, defaultdict
from itertools import product
from random import Random

def floorpow(n):
    assert n>0
    return 1<<(n.bit_length()-1)

def layouts(n):
    p=max(0,n.bit_length()-1)//2
    for W in range(1,p+1):
        if W&(W-1) or p+3*W*(1<<W)>n:
            continue
        t=floorpow((n-p)//(3*W*(1<<W)))
        L=t*W*(1<<W)
        assert L==floorpow((n-p)//3)
        assert p+3*L<=n<p+6*L
        yield p,W,t,L

def parse(x,n):
    p=max(n.bit_length()-1,0)//2
    W=x&((1<<p)-1)
    if not W or W&(W-1) or W>p or p+3*W*(1<<W)>n:
        return 0
    M=1<<W
    t=floorpow((n-p)//(3*W*M))
    def at(k,i,j):
        return (x>>(p+((k*t+i)*M+j)*W))&(M-1)
    return sum((at(1,i,at(0,i,j))&at(2,i,j)).bit_count()
               for i in range(t) for j in range(M))%2

legal=0
for n in range(65537):
    p=max(0,n.bit_length()-1)//2
    a=list(layouts(n))
    if p>=4:
        assert len(a)==p.bit_length()
    legal+=len(a)
print(f'Lengths 0..65536, {legal} legal layouts. Array lengths coincide at every length.')

# Exact bias for one list: conditioning on addresses, an unused Y word is free.
# A selected Y word has W independent bits. The average over Z vanishes
# unless every used Y word is zero.
for n in range(15):
    total=sum(parse(x,n) for x in range(1<<n))
    expected=0
    for p,W,t,L in layouts(n):
        M=1<<W
        signsum=sum(M**(M-len(set(a))) for a in product(range(M),repeat=M))
        assert M**M==2**(W*M)
        expected+=((1<<(3*L))-(signsum**t)*(1<<L))//2 << (n-p-3*L)
    assert total==expected
print('All 32767 raw inputs through length 14 matched the occupancy calculation.')

def select(a,W,v):
    single=Counter(a)
    buckets=defaultdict(list)
    for i,u in enumerate(a):
        if single[u]==1:
            buckets[u>>(2*v)].append(i)
    m=1<<v
    return [tuple(js[i:i+m]) for _,js in sorted(buckets.items()) for i in range(0,len(js)-m+1,m)]

def scatter(a,groups,perms):
    b=list(a)
    for block,perm in zip(groups,perms):
        for i,j in enumerate(block):
            b[j]=a[block[perm[i]]]
    return tuple(b)

# The toy block test is useful whenever a complete block exists, before
# the large-parameter packing estimate is invoked.
good=0
checked=0
for a in product(range(4),repeat=4):
    groups=select(a,2,1)
    if not groups:
        continue
    good+=1
    block=groups[0]
    first,second=block
    b=scatter(a,[block],[(1,0)])
    assert select(b,2,1)==groups and scatter(b,[block],[(1,0)])==a
    # For each permutation and each of the 256 Y arrays, compare the
    # coefficient of every Z bit. This checks all 65536 pairs by linearity.
    for new in (a,b):
        for y in product(range(4),repeat=4):
            frozen=list(y)
            frozen[a[first]]&=2
            frozen[a[second]]&=2
            coeff=[y[u]^frozen[u] for u in new]
            expect=[0]*4
            for j in block:
                expect[j]=y[new[j]]&1
            assert coeff==expect
            checked+=256
print(f'{good} small tables with a full block. Checked {checked} table, shuffle and data combinations by comparing all Z coefficients.')

rng=Random(139)
samples=0
for v,W in [(1,4),(2,5),(2,6),(3,6),(3,8),(4,8),(4,10)]:
    M,m=1<<W,1<<v
    for trial in range(48):
        a=tuple(rng.randrange(M) for _ in range(M))
        blocks=select(a,W,v)
        if m>=8 and sum(c==1 for c in Counter(a).values())>=M//4:
            assert len(blocks)>=M//(8*m)
        perms=[rng.sample(range(m),m) for _ in blocks]
        b=scatter(a,blocks,perms)
        assert select(b,W,v)==blocks
        assert all((i>>(2*v))==(j>>(2*v)) for i,j in zip(a,b))
        inv=[[g.index(i) for i in range(m)] for g in perms]
        assert scatter(b,blocks,inv)==a
        Y,Z=[[rng.randrange(M) for _ in a] for _ in range(2)]
        U,V=Y[:],Z[:]
        hard=0
        for block,g in zip(blocks,perms):
            for i,j in enumerate(block):
                U[a[j]]&=~(m-1)
                V[j]&=~(m-1)
                hard^=(Y[a[block[g[i]]]]&Z[j]&(m-1)).bit_count()%2
        def parity(y,z):
            return sum((y[u]&z[i]).bit_count() for i,u in enumerate(b))%2
        assert parity(Y,Z)==hard^parity(U,V)
        samples+=1
print(f'{samples} seeded shuffles through 1024 addresses checked high bits, inverse, packing and parity.')
