"""Independent exact tests for Note 154, Theorem 5.3(a) to (b)."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod


def matchings(v):
    if not v:
        yield ()
        return
    for i in range(1, len(v)):
        for rest in matchings(v[1:i] + v[i+1:]):
            yield ((v[0], v[i]),) + rest


def crosses(u, edge):
    x, y = edge
    return ((u >> x) ^ (u >> y)) & 1


def enumerate_cuts(n):
    rows = [u for u in range(1 << n) if u.bit_count() % 2]
    cols = list(matchings(tuple(range(n))))
    assert len(rows) == 2**(n-1) and len(set(cols)) == len(cols) == prod(range(1, n, 2))
    for edge in combinations(range(n), 2):
        assert sum(crosses(u, edge) for u in rows) == 2**(n-2)
    S = [[sum(crosses(u, e) for e in m) - 1 for m in cols] for u in rows]
    assert all(s >= 0 and s % 2 == 0 for row in S for s in row)
    assert {sum(col) for col in zip(*S)} == {(n-4)*2**(n-3)}
    assert any(min(row) != max(row) for row in S) == (n >= 6)
    print(f"K{n}  odd rows={len(rows)}  perfect matchings={len(cols)}  common sum at eps=0 is {sum(row[0] for row in S)}")
    return rows, cols, S


def psd(row):
    # Symmetric two-by-two block (a,b;b,c) followed by scalar blocks.
    a, b, c, *tail = row
    return min(a, c, a*c-b*b, *tail) >= 0


def trace(row, col):
    return sum(x*y for x, y in zip(row, col, strict=True)) + row[1]*col[1]


def verify(S, eps):
    # Congruence by the shear (1,1;0,1) on the first two coordinates.
    mu = [eps*(i % 5)/4 for i in range(len(S))]
    A = []
    for row, offset in zip(S, mu, strict=True):
        u, v, *tail = [s+eps-offset for s in row]
        A.append([u, u, u+v, *tail])
    p = len(S[0])
    Z = [[1, 0, 0] + [0]*(p-2), [1, -1, 1] + [0]*(p-2)]
    for j in range(2, p):
        Z.append([0, 0, 0] + [int(k == j) for k in range(2, p)])
    assert all(map(psd, A+Z))
    assert any(a[0]*b[1]+a[1]*b[2] != a[1]*b[0]+a[2]*b[1] for a, b in combinations(A, 2))
    H = [sum(t) for t in zip(*A)]
    C = trace(H, Z[0])
    assert psd(H) and C > 0 and all(trace(H, z) == C for z in Z)
    assert C + sum(mu) == (6-4+4*eps)*2**3
    for i, a in enumerate(A):
        new = [x+mu[i]*h/C for x, h in zip(a, H, strict=True)]
        assert psd(new)
        for j, z in enumerate(Z):
            assert trace(a, z)+mu[i] == trace(new, z) == S[i][j]+eps
    print(f"K6  eps={eps}  C={C}  all {len(S)*p} entries preserved in order {p}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for n in (4, 6, 8, 10):
        rows, cols, S = enumerate_cuts(n)
        if n == 6:
            row = S[rows.index(0b000111)]
            assert row[cols.index(((0, 3), (1, 2), (4, 5)))] == 0
            assert row[cols.index(((0, 3), (1, 4), (2, 5)))] == 2
            for eps in [Q(0), Q(1, 2), 1-Q(1, 2**100)]:
                verify(S, eps)
