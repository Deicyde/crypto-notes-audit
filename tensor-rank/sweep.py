"""Exact tests of the genuine-sampler witnesses and local polynomial lifts."""
from collections import Counter
from itertools import product, permutations
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O.")

# Sparse trivariate polynomials in dictionaries. We use exact identities,
# not equality of evaluations (which would identify t^p and t over F_p).
Z = (0, 0, 0)
T = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]


def term(c, index=Z):
    return {index: c % p} if c % p else {}


def add(*xs):
    out = {}
    for x in xs:
        for idx, c in x.items():
            out[idx] = (out.get(idx, 0) + c) % p
    return {i: c for i, c in out.items() if c}


def mul(*xs):
    r = term(1)
    for x in xs:
        r = add(*(term(c*b, tuple(i+j for i, j in zip(s, t)))
                  for s, c in r.items() for t, b in x.items()))
    return r


def dot(x, y):
    return add(*(mul(a, b) for a, b in zip(x, y)))


def jet(x):
    return [{i: c for i, c in f.items() if max(i) <= 1} for f in x]


def const(x):
    return tuple(f.get(Z, 0) for f in x)


def det(A):
    k = len(A)
    def signed(perm):
        s = sum(i > j for a,i in enumerate(perm) for j in perm[a+1:])
        return mul(term((-1)**s), *(row[j] for row, j in zip(A, perm)))
    return add(*(signed(perm) for perm in permutations(range(k))))


def cofactors(rows):
    v = [mul(term((-1)**j), det([row[:j]+row[j+1:] for row in rows]))
         for j in range(4)]
    assert all(not dot(v, r) for r in rows)
    return v


def normalize(v):
    t = next(x for x in v if x)
    return tuple((x*pow(t, -1, p)) % p for x in v)


def witnesses():
    x, y, z = [term(1, t) for t in T]
    jets, values = [], []
    for c in range(4):
        b1 = [x, y, z, mul(term(c), x, x)]
        a1 = [mul(term(-c), x), {}, {}, term(1)]
        b2 = [x, y, mul(z,z), mul(term(c), z, z)]
        a2 = [{}, {}, term(-c), term(1)]
        assert not dot(a1, b1) and not dot(a2, b2)
        assert jet(b1) == [x,y,z,{}] and jet(b2) == [x,y,{},{}]
        jets.append((a1,b1))
        values.append((a2,b2))
    for family in (jets, values):
        for i, (a, _) in enumerate(family):
            for j, (_, b) in enumerate(family):
                assert bool(dot(a, b)) == (i != j)
    assert len(set(v[0][0].get(T[0],0) for v in jets)) == 4
    assert len(set(const(v[0]) for v in values)) == 4
    print(f"Q={p}, d=3: four alternatives per table row, same later jets, 24 mismatched pairs rejected.")


def full(case):
    # Gradients e1,e2,e3. Add arbitrary pure quadratics plus genuine mixed terms.
    rows = []
    for i in range(3):
        rows.append([add(term(int(i==j)),term(case[4*i+j],T[i]),
                         term((i+1)*(j+2),T[(i+1)%3])) for j in range(4)])
    variables = [term(1,t) for t in T]
    b = [dot(variables, col) for col in zip(*rows)]
    a = cofactors(rows)
    assert not dot(a,b)
    u = const(a)[3]
    assert u and const(a)[:3] == (0,0,0)
    recovered = tuple((-a[i].get(T[i],0)*pow(u,-1,p)) % p for i in range(3))
    assert recovered == case[3::4]
    return recovered


def drop(c):
    # In the original variables T_1=t_1+t_3, T_2=t_2+t_3, T_3=t_3.
    x,y,z = [term(1,t) for t in T]
    rows = [[term(1),{},z,x], [{},term(1),y,z], [term(t) for t in c]]
    weights = [add(x,z), add(y,z), mul(z,z)]
    b = [dot(weights, col) for col in zip(*rows)]
    # Altering c affects no recorded coefficient of b.
    assert jet(b) == jet([dot(weights[:2], col) for col in zip(*rows[:2])])
    a = cofactors(rows)
    assert not dot(a,b)
    v = const(a)
    assert v[:2] == (0,0)
    assert sum(i*j for i,j in zip(v,c)) % p == 0
    assert any(v) == any(c[2:])
    return normalize(v[2:]) if any(v) else None


if __name__ == "__main__":
    p = 4294967311
    assert p >= 4**16 and all(p % t for t in range(2, isqrt(p)+1))
    R = 3**2*2**8
    B1, B2 = 2*R**2, 2*R
    assert 9*(B2-1) < B1
    print(f"Prime above threshold {4**16}. B1={B1}, B2={B2}, minor degree <= {9*(B2-1)}.")
    witnesses()
    assert full(tuple(range(12))) == (3,7,11)
    assert drop((5,6,7,8)) is not None
    print("Both cofactor constructions passed over the admissible field.")
    p = 2
    recovered = Counter(full(c) for c in product(range(p),repeat=12))
    assert len(recovered)==p**3 and set(recovered.values()) == {p**9}
    print("All 4096 binary pure-square assignments yield 8 equally frequent recovered triples.")
    for p in (2,3,5):
        lines = Counter(drop(c) for c in product(range(p),repeat=4))
        assert lines.pop(None)==p**2
        assert len(lines)==p+1 and set(lines.values())=={p**2*(p-1)}
        print(f"Q={p}: {p**4} assignments, {p+1} good lines, {p*p*(p-1)} assignments per line.")
