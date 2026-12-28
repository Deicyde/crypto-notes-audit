"""Exact tests for Degree.md. Standard Python 3.10+."""
from itertools import combinations, product
from fractions import Fraction as F
from collections import Counter

p = F(63, 64)
vertices = list(product((0, 1), repeat=3))
edges = [(i, j) for i, j in combinations(range(8), 2) if (i ^ j).bit_count() == 1]
coordinates = [(-1, 2, 0, 0), (-1, 0, 2, 0), (-1, 0, 0, 2)]
odd = [(1, -2, -2, -2), (1, 2, 2, -2), (3, -2, -2, -4), (5, -2, -2, -2)]
mixed = [(1, -2, -2, -2), (3, -4, -2, -2), (3, -2, -4, -2), (5, -2, -2, -2)]
characters = [[(-1)**((i & j).bit_count()) for i in range(8)] for j in range(8)]


def degree(v):
    return max(i.bit_count() for i, chi in enumerate(characters)
               if sum(a*b for a, b in zip(v, chi)))


def test_family(name, forms, D):
    m = len(forms)
    A = (64*m - 1).bit_length()
    rows = [[c + a*x + b*y + d*z for x, y, z in vertices] for c,a,b,d in forms]
    assert all(all(row) for row in rows)
    cuts = [{g for g, row in enumerate(rows) if row[i]*row[j] < 0} for i,j in edges]
    assert all(cuts) and all({g} in cuts for g in range(m))
    assert (D == 3) == all(len(c) % 2 == 1 for c in cuts)
    if D == 2:
        # Product of rows zero and three separates two opposite pairs.
        z = [a*b for a,b in zip(rows[0], rows[3])]
        assert z[0] > 0 and z[7] > 0 and z[1] < 0 and z[6] < 0
        assert all(vertices[0][i]+vertices[7][i] == vertices[1][i]+vertices[6][i]
                   for i in range(3))
    table = {}
    total = pos = posmass = 0
    for k in product(range(A+1), repeat=m):
        v = [1]*8
        for row,j in zip(rows,k):
            v = [b*(a**j) for a,b in zip(row,v)]
        d = degree(v)
        table[k] = d
        if m == 3:
            assert d == sum(j % 2 for j in k)
        wt = 1 << sum(max(0,j-1) for j in k)
        total += d*wt
        if all(k):
            pos += d*wt
            posmass += wt
    assert posmass == ((1 << A)-1)**m
    cond, mean = F(pos, posmass), F(total, 1 << (m*A))
    assert cond >= F(D,3) and mean >= (D-F(m, 1 << A))/3
    print(name, 'cuts', sorted(Counter(map(len, cuts)).items()), 'vectors',len(table),
          'mean',mean, 'conditional',cond)
    return table


ds = test_family('coordinate', coordinates, 3)
test_family('odd', odd, 3)
test_family('mixed', mixed, 2)

# Verify the parity coupling before restoring the clipped mass, for both targets.
grid = [F(i,24) for i in range(8,25)]
cases = clipped = 0
for q in product(grid, repeat=3):
    for target in (0, 1):
        r = [min(x, F(2,3)) for x in q]
        h = r if target else [1-x for x in r]
        a = (sum(h)-1)/2
        law = {(1,1,1): a}
        for i, x in enumerate(h):
            law[tuple(int(i==j) for j in range(3))] = x-a
        if target == 0:
            law = {tuple(1-j for j in k): w for k,w in law.items()}
        assert sum(law.values()) == 1 and min(law.values()) >= 0
        assert all(sum(k)%2 == target for k in law)
        assert all(sum(w*k[i] for k,w in law.items()) == x for i,x in enumerate(r))
        # Restore each marginal by splitting mass on the zero bit.
        for i,x in enumerate(q):
            if x == r[i]:
                continue
            t = (x-r[i])/(1-r[i])
            for k,w in list(law.items()):
                if not k[i]:
                    law[k] -= w*t
                    b = k[:i]+(1,)+k[i+1:]
                    law[b] = law.get(b,0)+w*t
        assert sum(law.values()) == 1 and min(law.values()) >= 0
        assert all(sum(w*k[i] for k,w in law.items()) == x for i,x in enumerate(q))
        assert sum(w for k,w in law.items() if sum(k)%2 != target) <= sum(q)-sum(r)
        cases += 1
        clipped += list(q) != r
print('couplings', cases, 'with clipping', clipped)

# The fixed-cap optimum on three coordinates, including all boundary masses.
n, C = 3, 8
B = (1 << C)-1
law = Counter()
for k in product(range(1,C+1), repeat=n):
    w = p*F(1 << (sum(k)-n), B**n)
    law[k] += w
    for i,j in enumerate(k):
        if j == 1:
            law[k[:i]+(0,)+k[i+1:]] += w/2
law[(0,)*n] = 1-sum(law.values())
assert min(law.values()) >= 0 and sum(w for k,w in law.items() if all(k)) == p
assert all(w <= 2*law[k[:i]+(j-1,)+k[i+1:]]
           for k,w in law.items() if all(k) for i,j in enumerate(k))
cost = sum(w*ds[k] for k,w in law.items())
assert cost == p*n*(F(1,3)+F(n-1,6*B))
print('coordinate optimum with paper cap',cost,'support',len(law))

# The univariate optimum is checked on every geometric prefix.
for n in range(3,1025):
    A = (64*n-1).bit_length()
    C = A - A%2
    B = (1 << C)-1
    assert 2*B >= 63*n
    values = []
    for j in range(1,A+1):
        weights = [1 << t for t in range(j)]
        values.append(F(sum(weights[::2]),sum(weights))+F(n-1,6*sum(weights)))
    assert min(values) == F(1,3)+F(n-1,6*B)
    assert values.index(min(values))+1 == C
    if n in (3,5,9,17,1024):
        print('n',n,'cap',A,'best even cap',C,'minimum',p*n*min(values))
print('checked all prefix minima for n=3 through 1024')
