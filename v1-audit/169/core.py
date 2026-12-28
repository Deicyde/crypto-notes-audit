"""Single-failure assignments for the six conditions of Note 169.

A reduced cylinder retains all 14 zones, 7 address bits, 21-bit words, and
all 128 table constraints. Its dimensions do not satisfy Section 7.1.
"""
from collections import Counter
from itertools import product

C, H, A = 14, 3, 7
indices = tuple(product((0, 1), repeat=7))
columns = range(C)
sites = [(c,h) for h in range(H+1) for c in columns]
zero = (0,0,0)
target = 0
mask = (1 << A) - 1

def make(kind, p, l, a, banned=None):
    # The first label component is the identifier. Work from a full field
    # of labels, also assigning labels at absent sites.
    labels = {(c,h):[0,0,0] for c,h in sites}
    present = set(sites)
    stop = {}
    altered = None
    tables = [(1,1)]+[(0,0)]*6

    def jump(h):
        running = 0
        for c in columns:
            labels[c,h][2] = running
            running ^= (c==p) ^ (c==target)
        assert running == 0

    def peak():
        jump(H-1)
        labels[p,H][1] ^= 1
        labels[target,H][1] ^= 1

    if kind=='Tables':
        tables = [tuple((i!=j)<<s for i in (0,1)) for s,j in enumerate(banned)]
        for s,j in enumerate(banned):
            labels[2*s,H][0] = j
    elif kind in ('Bottom','Top','Up') or (kind=='Routing' and l==H-1):
        peak()
        if kind=='Top':
            labels[p,H][0] = a
        else:
            present -= {(p,h) for h in range(l+1,H+1)}
            if kind=='Up':
                labels[p,l+1][0] = a
            elif kind=='Routing':
                labels[p,l][0] = a
                stop[p,l] = 0
    elif kind=='Sum':
        labels[p,l][0] = a
        if l == 0:
            labels[p,1][1] = 1
        jump(max(1,l))
        for h in range(max(1,l)+1,H+1):
            labels[target,h][1] = 1
    else:
        assert kind in ('Side','Routing')
        if kind=='Side':
            labels[(p+1)%C,l][0] = a
        else:
            labels[p,l+1][0] = a
            stop[p,l] = A
        jump(l+1)
        altered = (p,l+1)
        for h in range(l+2,H+1):
            labels[target,h][1] = 1

    def pair(c,h):
        left = tuple(labels[c,h])
        i,f,g = labels[(c+1)%C,h]
        return left, (i,f,g^int((c,h)==altered))

    buckets = {}
    for c,h in present:
        tile = pair(c,h) + pair(c,min(H,h+1))
        addr = tile[0][0]
        for t in range(stop.get((c,h),2*A)+1):
            buckets[c,h,t,addr] = tile
            if t < 2*A:
                addr ^= (addr ^ tile[2 if t<A else 1][0]) & (1<<(t%A))
    return tables,buckets

def check(tables,B):
    # Check occupied buckets directly. For empty buckets only Bottom is
    # nonvacuous. Each group of identical Bottom requirements is tested once.
    hits = []
    for (c,h,t,a),tile in B.items():
        x,r,u,d = tile
        k = min(t,A)
        v = max(0,t-A)
        lm,rm = (1<<k)-1,(1<<v)-1
        expected = (x[0] & ~lm) | (u[0] & (lm^rm)) | (r[0] & rm)
        assert a==expected
        if t<2*A and B.get((c,h,t+1,a))!=tile and B.get((c,h,t+1,a^(1<<(t%A))))!=tile:
            hits.append(('Routing',c,h,a))
        if t==A and B.get((c,min(h+1,H),0,a),())[:2]!=(u,d):
            hits.append(('Up',c,h,a))
        if t==2*A:
            neighbor = B.get(((c+1)%C,h,0,a))
            if neighbor and neighbor[0]==r and neighbor[2]!=d:
                hits.append(('Side',c,h,a))
        if t==0 and u[1] != x[1]^x[2]^r[2]:
            hits.append(('Sum',c,h,a))
        if t==0 and h==H and x[1] != (tables[c//2][a&1] if c%2==0 else 0):
            hits.append(('Top',c,h,a))
    for c in columns:
        if B.get((c,0,0,0),())[:2]!=(zero,zero):
            hits.append(('Bottom',c,-1,0))
    if tables==[(1,1)]+[(0,0)]*6:
        assert all(tables[0][i]==1 for i in (0,1))
    else:
        for j in indices:
            val = 0
            for t,i in enumerate(j):
                val ^= tables[t][i]
            if not val:
                hits.append(('Tables',j))
    return hits

counts = Counter()
for c in columns:
    for kind,heights in [('Routing',range(H)),('Up',range(H)),('Side',range(H-1)),
                         ('Sum',range(H)),('Top',[H]),('Bottom',[-1])]:
        for h in heights:
            size = 1 if h<0 or (h==0 and kind in ('Sum','Side')) else 1<<A
            for a in range(size):
                goal = kind,c,h,a
                hits = check(*make(*goal))
                assert hits == [goal], (goal,hits)
                counts[kind] += 1
for j in indices:
    assert check(*make('Tables',0,0,0,j))==[('Tables',j)]
    counts['Tables']+=1
print('isolated failures',dict(counts))
assert sum(counts.values()) == C*((4*H-2)*(1<<A)+3) + len(indices)
print('total',sum(counts.values()))
