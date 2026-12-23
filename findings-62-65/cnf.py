"""Check false-clause multiplicity, including the two ends of each loop."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")

# With no address bits, a port view consists of its pointer and value.
# Exhaust the printed clause indices and all realizable local views.
for loops in range(3):
    ids = list(range(8-2*loops))
    for i in range(loops):
        ids.extend([8-2*loops+i]*2)
    for charge in (0,1):
        def violates(p):
            return sum((z >> 1) ^ (z & 1) for z in p)%2 != charge
        clauses = {p for p in product(range(4),repeat=8) if violates(p)}
        assert len(clauses)==4**8//2
        hits=0
        for v in product(range(4),repeat=8-loops):
            ports = tuple(v[i] for i in ids)
            # Only the unique pattern matching the ports can be false.
            bad = ports in clauses
            assert bad == violates(v[:8-2*loops])
            hits += bad
        assert hits==4**(8-loops)//2
    print(f'{loops} loops: {hits} realizable violations among {len(clauses)} printed clauses per charge')

# All hidden edge bits for the actual side-two graph. They cover all
# possibilities for the excess vector, regardless of address length.
def edges(n):
    for x,y in product(range(n),repeat=2):
        u = n*x+y
        for a,b in ((x+2*y,y),(x+2*y+1,y),(x,y+2*x),(x,y+2*x+1)):
            yield u,n*(a%n)+(b%n)
E=list(edges(2))
assert len(E)==16 and sum(u==v for u,v in E)==8
hist={}
for bits in product((0,1),repeat=len(E)):
    e=[1,0,0,0]
    local=[[] for _ in e]
    for (u,v),b in zip(E,bits):
        local[u].append(b)
        local[v].append(b)
        e[u]+=b
        e[v]-=b
    assert all(len(row)==8 for row in local)
    V=sum(sum(row)%2 != (i==0) for i,row in enumerate(local))
    assert sum(e)==1 and V==sum(z%2 for z in e)
    assert V==2*(sum(-(z//2) for z in e)+1)-1
    hist[V]=hist.get(V,0)+1
assert hist=={1:32768,3:32768}
print('False clauses on all 65536 assignments of hidden bits:',sorted(hist.items()))
