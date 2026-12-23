"""Finite checks for Covers.md. Python 3 standard library and exact arithmetic."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


class Blocks:
    def __init__(self, n):
        self.id = list(range(n))

    def join(self, a, b):
        x, y = self.id[a], self.id[b]
        if x != y:
            self.id = [x if z == y else z for z in self.id]

    def count(self):
        return len(set(self.id))


def multiply(a,b):
    # Polynomial representatives modulo X^6 + X + 1.
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        if a & 64:
            a ^= 67
        b >>= 1
    return out


M = [[multiply(a,b) for b in range(64)] for a in range(64)]
# Every nonzero element is a unit in this polynomial quotient.
inv = [0] + [M[a].index(1) for a in range(1,64)]


def rank(rows):
    pivots = {}
    for v in rows:
        while any(v):
            j = next(i for i,c in enumerate(v) if c)
            if j not in pivots:
                pivots[j] = [M[inv[v[j]]][c] for c in v]
                break
            v = [u ^ M[v[j]][w] for u,w in zip(v,pivots[j])]
    return len(pivots)


def small_grid(q,r):
    # Degree below 2, over a q by q subgrid of F_64. Relabel each fiber so
    # the edges with a zero coordinate (a spanning tree) act by identity.
    # Enumerate every assignment of permutations to the remaining edges.
    ident = tuple(range(r))
    labels = list(permutations(ident))
    distribution = Counter()
    for twists in product(labels,repeat=(q-1)**2):
        conn = Blocks(2*q*r)
        rows = []
        for x,y in product(range(q),repeat=2):
            p = twists[(x-1)*(q-1)+y-1] if x*y else ident
            for u,v in enumerate(p):
                i = x*r+u
                j = (q+y)*r+v
                conn.join(i,j)
                eq = [0]*(4*q*r)
                eq[2*i:2*i+2] = [1,y]
                eq[2*j:2*j+2] = [1,x]
                rows.append(eq)
        c = conn.count()
        dim = 4*q*r-rank(rows)
        assert dim <= 3*r+c
        if q == 3:
            assert dim == 3*r+c
        distribution[c,dim] += 1
    assert max(d for c,d in distribution if c==1) == 3*r+1
    print(f"K({q},{q}), k=2, r={r}, {sum(distribution.values())} lifts, counts by (components, dimension):")
    print(sorted(distribution.items()))


def binary_rank(rows):
    pivots = {}
    for z in rows:
        while z:
            i = z.bit_length()-1
            if i not in pivots:
                pivots[i] = z
                break
            z ^= pivots[i]
    return len(pivots)


def partitions(n, maximum=None):
    if n == 0:
        yield ()
        return
    top = n if maximum is None else min(maximum,n)
    for m in range(1,top+1):
        for rest in partitions(n-m,m):
            yield (m,)+rest


def vertex_tests():
    # A_0 is in sorted order. Each other column is any permutation of its
    # multiset. Nonzero interpolation coefficients scale column blocks and
    # do not affect rank. This tests the residual equations in characteristic 2.
    tested = 0
    for r in range(1,5):
        for sizes in partitions(r):
            count = len(sizes)
            origin = tuple(i for i,n in enumerate(sizes) for _ in range(n))
            perms = sorted(set(permutations(origin)))
            for k in range(1,4):
                for targets in product(perms,repeat=k):
                    graph = Blocks(count)
                    residuals = []
                    for j,old in enumerate(origin):
                        row = 0
                        for i,T in enumerate(targets):
                            graph.join(old,T[j])
                            row |= ((1 << old) ^ (1 << T[j])) << (count*i)
                        residuals.append(row)
                    assert binary_rank(residuals) >= count-graph.count()
                    tested += 1
    print(f"Vertex step: {tested} balanced patterns up to r=4, k=3.")


def vandermonde(points):
    rows=[]
    for x in points:
        powers=[1]
        for _ in range(16):
            powers.append(M[x][powers[-1]])
        rows.append(powers)
    return rows


def witness(n,r):
    A = set(range(1,33))
    assert 0 not in A and 33 not in A
    assert len(A)==len(set(range(64))-A)==32
    for group in (A,set(range(64))-A):
        rows = vandermonde(sorted(group))
        assert rank(rows[:17]) == 17
        assert rank(rows) == 17
    # The three possible moves of all 63^2 rectangle generators.
    def shift(x):
        i,j = x
        return (i+1)%n,j
    def twist(x):
        i,j = x
        return i,(j+int(i==1))%r
    start = (0,0)
    assert twist(start)==start
    assert twist(shift(start)) != shift(start)
    reached = {start}
    queue = [start]
    for x in queue:
        for y in (shift(x),twist(x)):
            if y not in reached:
                reached.add(y)
                queue.append(y)
    assert len(reached)==n*r
    counts = Counter("turn" if x in A and y in A else "twist" if (x,y)==(33,33) else "identity"
                     for x,y in product(range(1,64),repeat=2))
    assert counts == {"turn":1024, "twist":1, "identity":2944}
    # In the bivariate family the equality constraints at the changed
    # matching reduce to differences of the evaluation at (33,33).
    powers = vandermonde([33])[0]
    evaluation = [M[u][v] for u,v in product(powers,repeat=2)]
    constraints = []
    for j in range(r):
        record = [0]*(r*289)
        for block in (j,(j+1)%r):
            record[block*289:(block+1)*289] = evaluation
        constraints.append(record)
    loss = rank(constraints)
    assert loss == r-1
    lower = 289*r-loss
    assert lower == 288*r+1
    print(f"n={n}, r={r}: nonnormal stabilizer, transitive on {n*r} sheets.")
    print(f"Bivariate family dimension {lower}, normalized {Fraction(lower,n*r)}. "
          "Equality with the written upper bound.")


if __name__=="__main__":
    small_grid(3,3)
    small_grid(4,2)
    vertex_tests()
    witness(2048,2)
    witness(16,7)
