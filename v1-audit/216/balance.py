"""Check rebalancing with labeled vertices, unordered edges, and loops of degree two."""
from itertools import combinations
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def multigraphs(n):
    # Add edges at the first unsaturated vertex. Sorting their other ends
    # ensures a single visit to each edge multiset including parallel edges.
    left = [3]*n
    edges = []
    def visit(v, lower):
        while v < n and left[v] == 0:
            v += 1
            lower = v
        if v == n:
            yield tuple(edges)
            return
        for u in range(lower, n):
            if left[u] <= (u == v):
                continue
            left[v] -= 1
            left[u] -= 1
            edges.append((v, u))
            yield from visit(v, u)
            edges.pop()
            left[v] += 1
            left[u] += 1
    return visit(0, 0)


def components_of_side(side,neighbors):
    while side:
        part = todo = side & -side
        while todo:
            v = todo & -todo
            todo ^= v
            new = neighbors[v.bit_length()-1] & side & ~part
            part |= new
            todo |= new
        yield part
        side ^= part

def check(n):
    graphs = simple = sets = tight = tight_simple = triple = 0
    moves = tight_nonempty_cut = 0
    d = [abs(x.bit_count()-n//2) for x in range(1 << n)]
    for edges in multigraphs(n):
        assert len(edges) == n*3//2
        assert all(sum(int(i == u) + int(i == v) for u,v in edges) == 3 for i in range(n))
        is_simple = all(u != v for u,v in edges) and len(set(edges)) == len(edges)
        graphs += 1
        simple += is_simple
        cut = [sum(((x >> i) ^ (x >> j)) & 1 for i,j in edges) for x in range(1 << n)]
        width = min(k for k,t in zip(cut,d) if t == 0)
        neighbors = [0]*n
        for u,v in edges:
            neighbors[u] |= 1<<v
            neighbors[v] |= 1<<u
        full = (1<<n)-1
        for x,(k,t) in enumerate(zip(cut,d)):
            if k:
                assert width <= k+t
                tight_nonempty_cut += (width == k+t)
            big = x if 2*x.bit_count() >= n else full^x
            small = full^big
            parts = list(components_of_side(big,neighbors))
            # Move a component touching the smaller side first if one exists.
            parts.sort(key=lambda c: cut[c]==0)
            need = t
            for part in parts:
                if not need:
                    break
                if part.bit_count() <= need:
                    small |= part
                    need -= part.bit_count()
                else:
                    # Check every connected prefix of the required size.
                    # If the component has a boundary, include a boundary vertex.
                    boundary = sum(1<<i for i in range(n) if part>>i&1 and neighbors[i]&small)
                    choices = [m for m in range(1<<n) if m & part == m and
                               m.bit_count()==need and (not boundary or m & boundary) and
                               next(components_of_side(m,neighbors)) == m]
                    assert choices
                    for add in choices:
                        assert cut[small|add] <= k+t+(0 if k else 2)
                    moves += len(choices)
                    small |= choices[0]
                    need = 0
            assert need==0 and 2*small.bit_count()==n and cut[small]<=k+t+(0 if k else 2)
            sets += 1
            assert width <= k + min(t+2, 3*t)
            tight += width == k+t+2
            tight_simple += is_simple and width == k+t+2
            triple += t > 0 and width == k+3*t
    print('vertices',n,'connected prefixes checked',moves,'tight d at positive cut',tight_nonempty_cut)
    print('vertices',n,'graphs',graphs,'simple',simple,'sets',sets,
          'tight d+2',tight,'of those simple',tight_simple,'tight 3d with d>0',triple)


def components(size,edges):
    states = [(x.bit_count(),sum(((x>>i)^(x>>j)) & 1 for i,j in edges))
              for x in range(1<<size)]
    # Exact minimum number of crossing edges at each possible red count.
    width = {0:0}
    for m in range(1,102):
        updated = {}
        for r,c in width.items():
            for s,t in states:
                updated[r+s] = min(updated.get(r+s,10**9),c+t)
        width = updated
        assert width[m*size//2] == (size//2+2 if m%2 else 0)
    print('component size',size,'width for odd copies',size//2+2,
          'even copies 0, checked 1..101')


for n in (2,4,6):
    check(n)
k33 = [(a,b) for a in range(3) for b in range(3,6)]
assert min(sum((a in S)!=(b in S) for a,b in k33) for S in combinations(range(6),3)) == 5
print('K3,3 minimum bisection 5')
components(4,list(combinations(range(4),2)))
components(2,[(0,1)]*3)
nu = Q('0.08012')
bias = Q('0.00001')
for size in (4,2):
    ratio = Q(6,4) if size == 4 else Q(1,2)
    lower = Q(1,2) - bias - ratio*nu
    print('component size',size,'probability lower bound for either solid color',lower)
    assert lower == Q('0.37981' if size == 4 else '0.45993')
target = Q('0.1202')
rounded = Q(3,2)*nu + 3*bias
assert rounded == Q('0.12021') > target
a,b = (Q(x)-Q(1,10**12) for x in ['0.4599418','0.4599386'])
cost = Q(3,2)*(1-a-b)+Q(3,2)*abs(a-b)
assert cost == Q(3,2)-3*min(a,b) == Q('0.120184200003')
radius = 2**18 + 241
exponent = 525000//2-radius
assert exponent == 115 and cost+Q(3,2**exponent) < target
print('rounded cost',rounded,'pair cost',cost,'fluctuation at most 3/2^',exponent)
