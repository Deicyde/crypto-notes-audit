"""Three networks, prescribed out-degrees mod 3, and exact integral rounding."""
from itertools import product
from fractions import Fraction as F
from math import floor

if not __debug__:
    raise RuntimeError('Enable assertions')

# One matching, two parallel copies of each of the two triangles.
blocks = (range(3),range(3,6))
matching = [(i,i+3) for i in blocks[0]]
inner = [[(v[j],v[(j+1)%3]) for j in range(3) for _ in range(2)] for v in blocks]
edges = matching+inner[0]+inner[1]
def boundary(weights):
    z = [0]*6
    for (i,j),w in zip(edges,weights):
        z[i] += w
        z[j] -= w
    return tuple(z)

# The possible integer boundaries and one rounding for each.
rounding = {}
for bits in product((0,1),repeat=len(edges)):
    rounding[boundary(bits)] = bits

initial = [sum(i==v for i,j in edges) for v in range(6)]
count = 0
for a in product(range(3),repeat=5):
    want = a+(len(edges)-sum(a),)
    # h is the edge weight in [0,1/3]. Center it before solving.
    center = F(1,6)
    shift = boundary([center]*len(edges))
    y = [F(o-p,3)-s for o,p,s in zip(initial,want,shift)]
    total = sum(y[:3])
    t = (total-floor(total+F(1,2)))/3
    g = [t]*3
    for i,j in matching:
        y[i] -= t
        y[j] += t
    for v,local in zip(blocks,inner):
        r = {i:y[i] % 1 for i in v}
        k = sum(r.values())
        assert k.denominator==1
        for i in sorted(v,key=r.get,reverse=True)[:int(k)]:
            r[i] -= 1
        assert sum(r.values())==0 and max(r.values())-min(r.values())<=1
        g.extend((r[i]-r[j])/6 for i,j in local)
    h = [3*(u+center) for u in g]
    assert all(0<=u<=1 for u in h)
    d = boundary(h)
    assert all(x.denominator==1 for x in d)
    bits = rounding[d]
    directed = [(j,i) if b else (i,j) for (i,j),b in zip(edges,bits)]
    assert all((sum(i==v for i,j in directed)-want[v])%3==0 for v in range(6))
    count += 1
print("orientation choices",2**len(edges),"distinct integral boundaries",len(rounding))
print("compatible prescriptions tested at strength 3:",count)
