"""Finite tests for Normal.md, using only Python's standard library."""
from collections import deque
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")


class Field:
    """GF(64) from X^6+X+1 and GF(81) from X^4+X+2."""
    def __init__(self, p, e):
        self.q = q = p**e
        self.F = range(q)
        digits = [[a//p**i % p for i in range(e)] for a in self.F]

        def encode(v):
            return sum((z % p)*p**i for i,z in enumerate(v[:e]))

        def multiply(a,b):
            terms = [0]*(2*e-1)
            for i,j in product(range(e),repeat=2):
                terms[i+j] += digits[a][i]*digits[b][j]
            for k in range(2*e-2,e-1,-1):
                terms[k-e+1] -= terms[k]
                terms[k-e] -= (p-1)*terms[k]
            return encode(terms)

        self.mul = [[multiply(a,b) for b in self.F] for a in self.F]
        self.sub = [[encode([i-j for i,j in zip(digits[a],digits[b])])
                     for b in self.F] for a in self.F]
        self.inv = [0]+[self.mul[a].index(1) for a in range(1,q)]

    def factors(self, x, nodes):
        v = 1
        for c in nodes:
            v = self.mul[v][self.sub[x][c]]
        return v

    def rank(self, rows):
        pivots = {}
        for row in rows:
            for k,x in enumerate(row):
                if not x:
                    continue
                if k not in pivots:
                    pivots[k] = [self.mul[self.inv[x]][v] for v in row]
                    break
                for j in range(k,len(row)):
                    row[j] = self.sub[row[j]][self.mul[x][pivots[k][j]]]
        return len(pivots)


def test_erasure(p,e,h):
    f = Field(p,e)
    q = f.q
    d = 2*h
    a = q-2*d
    rng = Random(q)
    for case in range(5):
        A = set(range(1,a+1)) if not case else set(rng.sample(range(1,q),a))
        C = set(f.F)-A
        nodes = sorted(A)
        comp = sorted(C)
        vectors = []
        for u in comp:
            weights = []
            for x in nodes:
                other = A-{x}
                weight = f.mul[f.factors(u,other)][f.inv[f.factors(x,other)]]
                assert weight == f.mul[f.factors(u,A)][f.factors(x,C-{u})]
                weights.append(weight)
            vectors.append(weights)
        assert f.rank([r[:] for r in vectors]) == 2*d
        powers = [[1]*len(nodes)]
        for _ in range(d):
            powers.append([f.mul[x][v] for x,v in zip(nodes,powers[-1])])
        # For d-1 exceptional first coordinates the weight span and the
        # degree-d evaluations have zero intersection. At d the spans meet.
        for k in (1,d-1,d):
            for start in (0,d):
                rows = powers+vectors[start:start+k]
                assert f.rank([r[:] for r in rows]) == min(d+1+k,2*d)
    print(f"q={q}: 5 label sets, {5*a*2*d} Lagrange entries, "
          f"weights rank {2*d}, disjoint through {d-1} selected weights")


def action(n,r,at_one):
    def loc(x,y):
        return (x % n)*r+(y % r)
    pairs = list(product(range(n),range(r)))
    ring = tuple(loc(x+1,y) for x,y in pairs)
    switch = tuple(loc(x,y+int(not at_one or x==1)) for x,y in pairs)
    return ring,switch


def components(size, moves):
    # Equality constraints between vertex values. Each merge contributes
    # one to rank because it joins previously independent components.
    parent = list(range(size))

    def root(i):
        while i!=parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    rank = 0
    for move in moves:
        for x,y in enumerate(move):
            i,j = root(x),root(y)
            if i!=j:
                rank += 1
                parent[i] = j
    return size-rank


def regular_image(gens):
    identity = tuple(range(len(gens[0])))
    indices = {identity:0}
    pending = deque([identity])
    action_rows = [[] for _ in gens]
    while pending:
        g = pending.popleft()
        for row,s in zip(action_rows,gens):
            h = tuple(s[i] for i in g)
            if h not in indices:
                indices[h] = len(indices)
                pending.append(h)
            row.append(indices[h])
    return tuple(action_rows)


def base_dimension(moves):
    size = len(moves[0])
    b = components(size,moves[:1])
    assert components(size,moves) == 1
    # At m=2 use 17 x 17 interpolation coordinates for one ordinary solution.
    # Include all four exceptional crossings among them. Untouched coordinates
    # are subject only to the ring constraint. Each affected coordinate gets
    # one additional family of equalities from its own exceptional move.
    return (289-len(moves)+1)*b+sum(
        components(size,[moves[0],t]) for t in moves[1:])


def twins():
    for n,r in product((2,3,4),(2,3)):
        switched = action(n,r,True)
        direct = action(n,r,False)
        core = regular_image(switched)
        assert len(core[0]) == n*r**n
        assert len(regular_image(direct)[0]) == n*r
        assert base_dimension(switched) == base_dimension(direct) == 288*r+1
        assert base_dimension(core) == 288*r**n+1
        drop = Fraction(base_dimension(switched),n*r)-Fraction(base_dimension(core),n*r**n)
        assert drop == (Fraction(1,r)-Fraction(1,r**n))/n
        print(f"n={n}, r={r}: paired dimension {288*r+1}, core sheets {n*r**n}, "
              f"core dimension {base_dimension(core)}")
    for at_one in (True,False):
        assert base_dimension(action(2048,2,at_one)) == 577
    print("n=2048, r=2: both dimensions 577 on 4096 sheets, "
          "core size from order formula 2^2059")


def products():
    for n,rs in [(1,(1,1,1,2)),(2,(2,2,4,8)),(3,(1,3,3,9)),(2,(2,3,4,5))]:
        moduli = (n,)+rs
        size = prod(moduli)
        labels = {v:i for i,v in enumerate(product(*(range(m) for m in moduli)))}
        moves = []
        for k,m in enumerate(moduli):
            moves.append([labels[v[:k]+((v[k]+1)%m,)+v[k+1:]] for v in labels])
        dim = base_dimension(moves)
        assert Fraction(dim,size) == (285+sum(Fraction(1,r) for r in rs))/n
        print(f"n={n}, r={rs}: sheets={size}, dimension={dim}")


if __name__ == "__main__":
    test_erasure(2,6,8)
    test_erasure(3,4,9)
    twins()
    products()
