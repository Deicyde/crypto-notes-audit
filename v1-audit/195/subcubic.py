"""Exact finite checks for unweighted graphs. No external packages."""
from collections import deque
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Run without -O")


class Graph:
    def __init__(self):
        self.adj = []
        self.inlet = self.outlet = None

    def vertex(self):
        self.adj.append([])
        return len(self.adj)-1

    def edge(self, a, b):
        assert a != b and a not in self.adj[b] and b not in self.adj[a]
        self.adj[a].append(b)
        self.adj[b].append(a)
        assert max(len(self.adj[a]), len(self.adj[b])) <= 3

    def check(self):
        color = {0: 0}
        todo = [0]
        while todo:
            i = todo.pop()
            for j in self.adj[i]:
                if j not in color:
                    color[j] = 1-color[i]
                    todo.append(j)
                assert color[j] != color[i]
        assert len(color) == len(self.adj)
        assert sum(color.values())*2 == len(color)

    def add(self, part):
        offset = len(self.adj)
        self.adj.extend([[j+offset for j in row] for row in part.adj])
        if offset:
            r, s, t, u = (self.vertex() for _ in range(4))
            for a, b in [(self.outlet, r), (r, s), (s, offset+part.inlet), (r, t), (s, u)]:
                self.edge(a, b)
        else:
            self.inlet = part.inlet
        self.outlet = offset+part.outlet

    def nullity(self, q):
        # Eliminate the entire simple adjacency matrix, without using the block proof.
        basis = {}
        for row in self.adj:
            a = {i: 1 for i in row}
            while a:
                i = min(a)
                c = a[i]
                if i not in basis:
                    inv = pow(c, -1, q)
                    basis[i] = {j: (v*inv) % q for j, v in a.items()}
                    break
                for j, v in basis[i].items():
                    z = (a.get(j, 0)-c*v) % q
                    if z:
                        a[j] = z
                    else:
                        a.pop(j, None)
        return len(self.adj)-len(basis)


def template(p, sheets, x, y):
    # M = 1 - X. Two generator images in the cyclic sheet group are x and y.
    # The first two rows below give the diagonal blocks. The last three
    # bundles are zero in characteristic p but connect the sheets.
    bundles = [(0, 0, 0, p), (1, 1, 0, p), (0, 1, 0, 1), (0, 1, x, p-1),
               (0, 1, 0, p), (0, 1, x, p), (0, 1, y, p)]
    G = Graph()
    incident = {(side, i, t): [] for side, i, t in product(range(2), range(2), range(sheets))}
    for i, j, step, count in bundles:
        for _ in range(count):
            for t in range(sheets):
                a, b = G.vertex(), G.vertex()
                G.edge(a, b)
                incident[0, i, t].append(a)
                incident[1, j, (t+step) % sheets].append(b)
    for ports in incident.values():
        for a, b in zip(ports, ports[1:]):
            for _ in range(3):
                c = G.vertex()
                G.edge(a, c)
                a = c
            G.edge(a, b)
    G.inlet = incident[1, 0, 0][0]
    G.outlet = incident[0, 0, 0][0]
    assert G.inlet in G.adj[G.outlet]
    assert len(G.adj) == (48*p-12)*sheets
    G.check()
    return G


def balls(A, B, r):
    """For every root, construct a rooted bijection, checking all induced edges."""
    assert len(A.adj) == len(B.adj)
    for root in range(len(A.adj)):
        todo = deque([(root, 0)])
        f, seen = {root: root}, {root}
        while todo:
            a, d = todo.popleft()
            b = f[a]
            if d == r:
                continue
            assert len(A.adj[a]) == len(B.adj[b])
            for s, t in zip(A.adj[a], B.adj[b]):
                if s not in f:
                    assert t not in seen
                    f[s] = t
                    seen.add(t)
                    todo.append((s, d+1))
                assert f[s] == t
        for a, b in f.items():
            assert {f[t] for t in A.adj[a] if t in f} == seen.intersection(B.adj[b])
    return len(A.adj)


primes = (2, 3, 5)
tests = (*primes, 7)
sheets = 10
sides = [Graph(), Graph()]
for p in primes:
    parts = []
    for i, x in enumerate((1, 2)):
        G = template(p, sheets, x, 3)
        parts.append(G)
        result = [G.nullity(q) for q in tests]
        assert result == [2*(sheets+gcd(sheets, x)) if p == q else 0 for q in tests]
        print("p", p, "shift", x, "vertices", len(G.adj), "nullities", result)
        sides[i].add(G)
    print("matched radius-8 balls", balls(*parts, 8))
for i, G in enumerate(sides):
    G.check()
    result = [G.nullity(q) for q in tests]
    assert result == [2*(sheets+1+i)]*3 + [0]
    print("joined", len(G.adj), "vertices, nullities", result)
print("joined root pairs at radius 8", balls(*sides, 8))

# Small cycles and paths in characteristics 2, 3 and 5. Every component
# has at most two dimensions of nullity, including the isolated vertex.
cases = 0
for n in range(1, 51):
    G = Graph()
    for j in range(n):
        G.vertex()
        if j:
            G.edge(j-1, j)
    for p in tests:
        assert G.nullity(p) == n % 2
        cases += 1
    if n >= 3:
        G.edge(n-1, 0)
        for p in tests:
            assert G.nullity(p) == (2 if n % 4 == 0 else 1 if p == 2 and n % 2 else 2 if p == 2 else 0)
            cases += 1
print("path and cycle checks", cases)
