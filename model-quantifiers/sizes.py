"""Check grid incidence, encoding length, and a disconnected example. Python 3."""
from itertools import product, combinations
from math import comb


def counts(q, m):
    u = 3*m*q**3*(2+(m-1)*q)**2
    rows = [comb(3,i)*2**(3-i)*(m-1)**i*q**(6+3*i+comb(i,2)) for i in range(4)]
    return u, sum(rows), sum((3+i)*n for i,n in enumerate(rows))


def geometry(m):
    # Build faces from corners, then edges by incidence with two adjacent vertices.
    V = list(product(range(m+1), repeat=3))
    E, F = set(), []
    for v in V:
        dirs = [i for i in range(3) if v[i] < m]
        for d in dirs:
            w = tuple(x + (i == d) for i,x in enumerate(v))
            E.add(frozenset((v,w)))
        for a,b in combinations(dirs,2):
            F.append(frozenset(tuple(x + (i==a)*s + (i==b)*t for i,x in enumerate(v))
                               for s,t in product(range(2), repeat=2)))
    return [sum(e <= f for f in F) for e in E], [
        (sum(v in e for e in E), sum(v in f for f in F)) for v in V]


def bits(q, n, ones):
    return 2*n + 3 + sum(a*(a+2*j+5 + n**j*(4+j*j+2*j+j*n))
                         for j,a in [(1,q),(2,q-1)]) + 2*ones


def unary(n):
    return "10"*n+"0"


def pair(x, y):
    return "1"+x+y


def write_function(pairs):
    return "".join("1"+pair(k,v) for k,v in sorted(pairs)) + "0"


def encode(q, n, raw):
    # Independently serialize the tree of nested sigma types and finite tables.
    symbols, stream = [], iter(raw)
    for j, count in [(1,q), (2,q-1)]:
        for index in range(count):
            entries = []
            for arg in product(range(n), repeat=j):
                key = write_function((unary(i),unary(x)) for i,x in enumerate(arg))
                entries.append((key, "100" if next(stream) else "0"))
            symbols.append((pair(unary(j),unary(index)),write_function(entries)))
    assert next(stream, None) is None
    return pair(unary(n), write_function(symbols))


def disconnected():
    # Four unknowns X[e,z], two disjoint edges e, each with two endpoints.
    # At each endpoint the rows indexed by z force X[e,z] = c[v] + z.
    mismatches = []
    for c in product(range(2), repeat=4):
        accepts = sum(c) % 2 == 0
        solves = any(all(x[2*(v//2)+z] == (c[v]^z)
                         for v in range(4) for z in range(2))
                     for x in product(range(2), repeat=4))
        assert solves == (c[0] == c[1] and c[2] == c[3])
        if accepts != solves:
            mismatches.append(c)
    assert len(mismatches) == 4 and (1,0,1,0) in mismatches
    print("two disjoint edges, globally even but inconsistent:", mismatches)


if __name__ == "__main__":
    serializations = 0
    for q in (2,3):
        for n in range(3):
            for raw in product(range(2), repeat=q*n+(q-1)*n**2):
                assert len(encode(q,n,raw)) == bits(q,n,sum(raw))
                serializations += 1
    print("small relation tables serialized and checked:", serializations)
    for m in range(1,8):
        edge_faces, vertex_counts = geometry(m)
        for q in (2,3,4,6):
            u = sum(q**(1+f) for f in edge_faces)
            r = sum(q**(d+f) for d,f in vertex_counts)
            c = sum(d*q**(d+f) for d,f in vertex_counts)
            assert (u,r,c) == counts(q,m)
        u,r,c = counts(2,m)
        print(f"m={m} q=2 unknowns={u} rows={r} incidences={c} "
              f"atoms={u+r} table_bits={bits(2,u+r,r+c)}")
    disconnected()
