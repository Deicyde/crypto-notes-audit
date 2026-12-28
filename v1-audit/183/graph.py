"""Note 183, K=2. Enumerate all potentially contributing terms on a sparse graph."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import factorial

if not __debug__:
    raise SystemExit("Run with assertions enabled")

q = 256
n = q**5 - 1
u, v, a, b = range(4)
y, z = 4, 5
L, R = range(6,24), range(24,44)
X = set(L) | set(R)
coords = [(0,0,0,0,0), (2,0,0,28,232), (2,0,0,0,0), (0,0,0,28,232)]
coords += [(10,i,i*i % 41,0,0) for i in range(40)]
V = range(len(coords))
assert len(set(coords)) == len(V) == 44
assert all(len(p) == 5 and all(0 <= t < q for t in p) for p in coords)

def add(i,j):
    return tuple(x+y for x,y in zip(coords[i],coords[j],strict=True))

def dist(i,j):
    return sum((x-y)**2 for x,y in zip(coords[i],coords[j],strict=True))

def kept(i,j):
    return 4*abs(2*dist(i,j)-109225) >= 5

sums = defaultdict(list)
for p in combinations_with_replacement(V,2):
    sums[add(*p)].append(p)
assert [pairs for pairs in sums.values() if len(pairs) > 1] == [[(u,v),(a,b)]]
assert not kept(u,v) and not kept(a,b) and kept(u,b)
assert dist(u,v) == dist(a,b) == 54612
assert sum(x!=y for x,y in zip(coords[u],coords[a],strict=True)) == 1

# Process u and a first in the zero-initialized squared-distance coloring.
colors = {}
for i in (u,a):
    neighbors = set()
    for j,t in enumerate(coords[i]):
        for d in (-1,1):
            if 0 <= t+d < q:
                p = coords[i][:j] + (t+d,) + coords[i][j+1:]
                neighbors.add(colors.get(p,0))
    colors[coords[i]] = next(c for c in range(8192) if c not in neighbors)
assert colors[coords[u]] == colors[coords[a]] == 1

adj = [set() for i in V]
def connect(left,right):
    for i,j in product(left,right):
        assert i!=j
        adj[i].add(j)
        adj[j].add(i)
connect(L,R)
connect(X,(u,b,y,z))
connect((y,),(z,u,v))
connect((z,),(a,b))
connect((a,),(b,))
assert all(adj)

def clique(k, candidates):
    if not k:
        return True
    return any(clique(k-1, {j for j in candidates & adj[i] if j > i}) for i in candidates)

assert clique(4,set(V)) and not clique(5,set(V))
print(f"{n} vertices, {len(V)} nonisolated, {sum(map(len,adj))//2} edges, clique number 4")

# Count all T*A*B assignments for ordered p,q directly by intersections.
def terms(p,r):
    i,j = p
    h,l = r
    if l not in adj[h]:
        return 0
    xs, ys, zs = adj[i] & adj[l], adj[i] & adj[j], adj[h] & adj[l]
    total = 0
    for Y in ys:
        for Z in zs & adj[Y]:
            pool = xs & adj[Y] & adj[Z]
            total += sum(len(pool & adj[x]) for x in pool)
    return total

assert sum(terms(p,p) for p in product(V,repeat=2)) == 0
labels = defaultdict(list)
for p in product(V,repeat=2):
    if not kept(*p):
        labels[add(*p),dist(*p)].append(p)
live = {(p,r):count for ps in labels.values() for p,r in product(ps,repeat=2)
        if p != r and (count := terms(p,r))}
assert live == {((u,v),(a,b)):720}
print("Nonzero ordered cross terms before coloring:", live)
# Independently form the correction by kept row s=(i,l), inner index (h,j).
# Sum G*Q by fixing the ordered x vertices before the Y and Z vertices.
def weighted_row(i,l,h,j):
    if l not in adj[h]:
        return 0
    xs = adj[i] & adj[l]
    total = 0
    for x in xs:
        for other in xs & adj[x]:
            both = adj[x] & adj[other]
            ys = both & adj[i] & adj[j]
            zs = both & adj[l] & adj[h]
            total += sum(len(adj[Y] & zs) for Y in ys)
    return total

index = {point:i for i,point in enumerate(coords)}
row_terms = {}
for i,l in product(V,repeat=2):
    if not kept(i,l):
        continue
    assert weighted_row(i,l,i,l) == 0
    for h in adj[l]:
        j = index.get(tuple(x-y for x,y in zip(add(h,l),coords[i],strict=True)))
        if j is None or kept(i,j) or kept(h,l) or dist(i,j) != dist(h,l):
            continue
        if (value := weighted_row(i,l,h,j)):
            row_terms[(i,l),(h,j)] = value
assert row_terms == {((u,b),(a,v)):720}
print("Nonzero (kept row, inner index) before coloring:", row_terms)
for name, same in (("first-fit",True),("paper",False)):
    main = sum(count for (p,r),count in live.items() if same)
    corr = sum(row_terms.values()) if same else 0
    assert main == corr
    print(f"{name}: main {main}, correction {corr}, count {abs(main-corr)//factorial(6)}")
for mixed in (sum(live.values()),-sum(live.values())):
    assert abs(mixed)//factorial(6) == 1
    print(f"mixed sum {mixed}, count after absolute value and division: 1")
