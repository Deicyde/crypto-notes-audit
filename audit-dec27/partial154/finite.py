"""Small complete enumerations for the matching comparison. Standard library only."""
from itertools import combinations, permutations, product
from collections import Counter
from math import prod

def row(v, d, z):
    # Even-regular cycle with parallel edges. Each edge has its own bit.
    adjacent = [[] for _ in range(v)]
    for i in range(v):
        for j in range(d//2):
            e = i * (d//2) + j
            for u in (i, (i+1) % v):
                adjacent[u].append(e)
    ports, pairs, exposed, bits = {}, [], [], []
    for u, E in enumerate(adjacent):
        b = (sum(z[e] for e in E) + (u != 0)) % 2
        inputs = [(('edge', e), z[e]) for e in E] + [(('violation', u), b)]
        if not u:
            inputs.append((('zero', u), 0))
        g = 0
        while True:
            if len(inputs) > 3:
                h = (('carry', u, g), int(inputs[0][1] == inputs[1][1]))
                gate = inputs[:2] + [h]
                inputs = [h] + inputs[2:]
            else:
                gate = inputs
                inputs = []
            g += 1
            assert len(gate) == 3 and sum(x for _, x in gate) % 2 == 1
            inner = {}
            for i, (name, x) in enumerate(gate):
                if name[0] == 'violation':
                    exposed.append(len(bits))
                else:
                    ports.setdefault(name, []).append(len(bits))
                bits.append(x)
                for j, (_, y) in enumerate(gate):
                    if j != i:
                        inner[i,j] = len(bits)
                        bits.append(int(x == y == 0))
                assert sum(bits[-3:]) == 1
            pairs.extend((inner[i,j],inner[j,i]) for i,j in combinations(range(3),2))
            if not inputs:
                break
    ports['zero',0].append(len(bits))
    bits.append(0)
    pairs.extend(tuple(xs) for xs in ports.values())
    n = 9*(d-1)*v+10
    assert len(bits) == n and sum(bits) == 3*((d-1)*v+1) and sum(bits) % 2 == 1
    assert all(bits[i] == bits[j] for i,j in pairs)
    assert sorted([i for p in pairs for i in p] + exposed) == list(range(n))
    assert len(exposed) == v
    # Recount violations from the cyclic indexing alone.
    block = [sum(z[u*d//2:(u+1)*d//2]) for u in range(v)]
    violations = sum((block[u-1]+block[u]) % 2 != (u != 0) for u in range(v))
    assert sum(bits[i] for i in exposed) == violations
    return pairs, exposed, bits, violations

def balance(X, R, free, paid, scale, twice_eta):
    # Units of 1/scale. Directions on pairs are immaterial.
    deg = Counter()
    for (i,j), w in paid.items():
        deg[i] += w
        deg[j] += w
    excess = [deg[i]-scale*(i in R) for i in range(len(X))]
    budget = scale*len(R)+twice_eta-2*sum(paid.values())
    assert budget >= 0 and min(excess) >= 0
    adj = sum(2*w for (i,j),w in paid.items() if X[i] and X[j])
    adj += sum(excess[i] for i,x in enumerate(X) if not x) + budget
    def cut(weights):
        return sum(w for (i,j),w in weights.items() if X[i] != X[j])
    got = cut(free)+cut(paid)-scale+adj
    assert got == scale*(sum(X[i] for i in R)-1)+twice_eta+cut(free)
    return got

for v,d in [(4,2),(4,4),(6,4)]:
    layout = None
    counts = Counter()
    for z in product(range(2),repeat=v*d//2):
        p,r,x,b = row(v,d,z)
        if layout is None:
            layout = p,r
        assert layout == (p,r)
        # A matching completion plus a paid edge of weight 1/8, eta=1/4.
        free = {e:8*10**(50+i%7) for i,e in enumerate(p)}
        paid = dict.fromkeys(zip(r[::2],r[1::2]),8)
        paid[r[0],p[0][0]] = 1
        assert balance(x,r,free,paid,8,4) == 8*(b-1)+4
        counts[b] += 1
    print('cycle',v,'degree',d,'N',len(x),'assignments',sum(counts.values()),
          'violations',sorted(counts.items()))

def partial(S):
    if not S:
        yield ()
        return
    i,*tail = S
    yield from partial(tail)
    for j in tail:
        for p in partial([a for a in tail if a != j]):
            yield ((i,j),)+p

n = 8
total = crossing = layouts = 0
for p in partial(list(range(n))):
    layouts += 1
    r = sorted(set(range(n)) - {a for e in p for a in e})
    free = {e:8*(10**70+i) for i,e in enumerate(p)}
    paid = dict.fromkeys(zip(r[::2],r[1::2]),8)
    edge = next(e for e in combinations(range(n),2) if e not in p)
    paid[edge] = paid.get(edge,0)+1
    for x in product(range(2),repeat=n):
        balance(x,r,free,paid,8,4)
        crossing += any(x[i] != x[j] for i,j in p)
        total += 1
print('K8 partial matchings',layouts,'rows tested',total,'with crossing free pair',crossing)

def sign(p):
    return (-1)**sum(p[i]>p[j] for i,j in combinations(range(3),2))

orders = list(permutations(range(3)))
hist = Counter()
for s in product((-1,1),repeat=9):
    scores = [sign(p)*prod(s[3*i+p[i]] for i in range(3)) for p in orders]
    assert prod(scores) == -1
    hist[scores.count(1)] += 1
assert set(hist)=={1,3,5}
print('3 by 3 signs, number of positive determinant terms',sorted(hist.items()))

def compositions(n,k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for t in compositions(n-i,k-1):
                yield (i,)+t

q = 20
tested = 0
for w in compositions(q,5):
    A = [[(-1 if i == j else 1)*sum(t for p,t in zip(orders[1:],w) if p[i] == j)
          for j in range(3)] for i in range(3)]
    det = sum(sign(p)*prod(A[i][p[i]] for i in range(3)) for p in orders)
    assert det >= sum(t**3 for t in w) and 25*det >= q**3
    tested += 1
print('five-permutation hull, denominator',q,'determinants tested',tested)
