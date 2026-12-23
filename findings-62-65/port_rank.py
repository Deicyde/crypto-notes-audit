"""Exact binary row spaces for the eight-port and crossing-edge functions."""
from itertools import product
from collections import Counter
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

def graph(n):
    # Each edge is named by its outgoing port and base point.
    def edge(i,x,y):
        return (i*n + x%n)*n + y%n
    for x,y in product(range(n),repeat=2):
        incoming = ((x-2*y,y),(x-2*y-1,y),(x,y-2*x),(x,y-2*x-1))
        yield tuple((edge(i,x,y),edge(i,*incoming[i])) for i in range(4))

def row(ports,addresses,q):
    full = cut = 0
    for i,(a,b) in enumerate(ports):
        pair = (1 << (a*q+addresses[2*i])) ^ (1 << (b*q+addresses[2*i+1]))
        full ^= pair
        if a!=b:
            cut ^= pair
    return full,cut

def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            p=x.bit_length()-1
            if p not in pivots:
                pivots[p]=x
                break
            x ^= pivots[p]
    return len(pivots)

def inspect(n,q):
    vertices = list(graph(n))
    counts = Counter(sum(a==b for a,b in ports) for ports in vertices)
    assert counts == Counter({0:(n-2)**2,1:4*(n-2),2:4})
    full,cut = [],[]
    special = []
    for ports in vertices:
        if any(a==b for a,b in ports):
            special.append(row(ports,[0]*8,q))
            for i,(a,b) in enumerate(ports):
                if a==b:
                    for addr in range(1,q):
                        trial = [0]*8
                        trial[2*i+1] = addr
                        special.append(row(ports,trial,q))
        for addresses in product(range(q),repeat=8):
            x,y = row(ports,addresses,q)
            full.append(x)
            cut.append(y)
    R=rank(full)
    C=rank(cut)
    assert len(full)==n*n*q**8
    assert R==4*n*n*(q-1)+n*n-1 and R-C==4*n*(q-1)
    print(f'side={n}, addresses={q}, rows={len(full)}, full rank={R}, erased rank={C}, difference={R-C}')
    A,B=zip(*special)
    assert rank(A)-rank(B)==R-C
    if n>=3:
        assert rank(A)==len(A)==(4*n-4)+4*n*(q-1)
        assert rank(B)==4*n-4
    if (n,q)==(3,2):
        # Generate both column spaces without solving any system by search.
        def outputs(M):
            basis={}
            for j in range(4*n*n*q):
                z=sum(((x>>j)&1)<<i for i,x in enumerate(M))
                for b in sorted(basis,reverse=True):
                    if (z>>b)&1:
                        z ^= basis[b]
                if z:
                    basis[z.bit_length()-1]=z
            vals=[0]
            for b in basis.values():
                vals += [y^b for y in vals]
            return set(vals)
        F,G=outputs(A),outputs(B)
        assert G<F and len(G)==256 and len(F)==1<<20
        print('  20 selected rows, feasible targets',len(F),'vs',len(G),
              'disagreements',len(F-G),'out of',1<<20)
        assert len(full)-R==2260

for n in range(2,65):
    mult = Counter(sum(a==b for a,b in E) for E in graph(n))
    assert mult == Counter({0:(n-2)**2,1:4*(n-2),2:4})
print('Loop counts agree for every side from 2 to 64.')
for args in [(2,2),(3,2),(4,2),(5,2),(7,2),(3,3),(4,3),(3,4)]:
    inspect(*args)
