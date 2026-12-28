"""Expand actual degree-two tuples in characteristic two and recompute cokernel dimensions."""
from itertools import combinations
from functools import lru_cache

# F_16 in the basis 1, a, a^2, a^3 with a^4 = a + 1.
def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x = (x << 1) ^ (19 if x & 8 else 0)
        y >>= 1
    return z


M = [[mul(x, y) for y in range(16)] for x in range(16)]
inv = [0] + [M[x].index(1) for x in range(1, 16)]


def add(table, k, v):
    table[k] = table.get(k, 0) ^ v
    if not table[k]:
        del table[k]


def rank(cols):
    pivots = {}
    for col in cols:
        while col:
            i = min(col)
            if i not in pivots:
                u = inv[col[i]]
                pivots[i] = {j: M[u][v] for j, v in col.items()}
                break
            c = col[i]
            for j, v in pivots[i].items():
                add(col, j, M[c][v])
    return len(pivots)


@lru_cache(None)
def pieces(n, e):
    return tuple(sum(1 << i for i in js) for js in combinations(range(n), e))


# Polynomial matrices use keys (output, input, mask of the monomial).
def hilbert(n, r, A, killed=0):
    def columns(e):
        for mat in A:
            c = {}
            for (i, j, t), v in mat.items():
                if not t & killed:
                    for s in pieces(n, e - 2):
                        if not s & (t | killed):
                            add(c.setdefault((j, s), {}), (i, t | s), v)
            yield from c.values()
    return [r * sum(not s & killed for s in pieces(n, e)) -
            (rank(columns(e)) if e >= 2 else 0) for e in range(n + 2)]


def product(A, B):
    out = {}
    for (i, k, s), x in A.items():
        for (l, j, t), y in B.items():
            if k == l and not s & t:
                add(out, (i, j, s | t), M[x][y])
    return out


def validate(A):
    for i, mat in enumerate(A):
        assert not product(mat, mat)
        for earlier in A[:i]:
            assert product(mat, earlier) == product(earlier, mat)


def lift(n, A):
    out = [{} for _ in A]
    for i, mat in enumerate(A):
        for (r, c, s), x in mat.items():
            for t in (0, *(1 << j for j in range(n) if s >> j & 1)):
                add(out[i], (r, c, s if not t else (s ^ t) | (1 << n)), x)
    return out


@lru_cache(None)
def blocks(s, i, a):
    # p_j = j as distinct field elements. q_1=t^2 and q_2=t^2+1.
    j, k = (b for b in range(s.bit_length()) if s >> b & 1)
    f = [[0] * 6 for _ in range(2)]
    f[i][a:a+3] = [M[j][k], j ^ k, 1]
    # Solve w_0 + q_l w_l = f_l simultaneously by remaindering.
    u, v = f[0], f[1]
    w0 = [u[0], u[1], u[0] ^ v[0] ^ v[2] ^ v[4], u[1] ^ v[1] ^ v[3] ^ v[5]]
    w1 = [u[2] ^ w0[2], u[3] ^ w0[3], u[4], u[5]]
    w2 = [v[0] ^ w0[0], v[1] ^ w0[1], v[4], v[5]]
    for b in range(6):
        base = w0[b] if b < 4 else 0
        assert u[b] == (base ^ (w1[b-2] if b >= 2 else 0))
        assert v[b] == (base ^ (w2[b] if b < 4 else 0) ^ (w2[b-2] if b >= 2 else 0))
    return tuple((l, b, y) for l, w in enumerate((w0, w1, w2))
                 for b, y in enumerate(w) if y)


def expand(A):
    out = [{}, {}, {}]
    for i, mat in enumerate(A):
        for (r, c, s), x in mat.items():
            for a in range(4):
                for l, b, y in blocks(s, i, a):
                    add(out[l], (4*r+a, 4*c+b, s), M[x][y])
    return out


def check(n, r, A):
    B = lift(n, A)
    D = expand(B)
    for mats in [A, B, D]:
        validate(mats)
    H = hilbert(n, r, A) + [0]
    whole = hilbert(n+1, r, B)
    assert whole == [a+b for a, b in zip(H, [0]+H)]
    for j in range(n+1):
        assert hilbert(n+1, r, B, 1 << j) == H
    plus = hilbert(n+1, 4*r, D)
    assert plus[0] == 4*r
    for e in range(1, n+3):
        assert plus[e] == (n+1)*H[e] + (4+e-n-1)*whole[e]
        assert plus[e] == (4+e)*H[e] + (4+e-n-1)*H[e-1]
    return H, plus


for n in (3, 4):
    def form(b):
        return {(0, 0, t): 1 for j, t in enumerate(pieces(n, 2)) if b >> j & 1}
    end = 1 << len(pieces(n, 2))
    pairs = [(b, 0) for b in range(end)]
    pairs += [(b, c) for b in range(1, end) for c in range(b+1, end) if c < b ^ c]
    for b, c in pairs:
        check(n, 1, [form(b), form(c)])
    print(f'n={n}, d=m=2, binary subspaces of dimension at most two: {len(pairs)}')
print('x1 x2 and x3 x4, raw dimensions:', check(4, 1, [{(0, 0, 3): 1}, {(0, 0, 12): 1}]))
print('size-two input, raw dimensions:', check(4, 2, [
    {(0, 0, 3): 1, (1, 1, 3): 1, (0, 1, 5): 1},
    {(0, 0, 12): 1, (1, 1, 12): 1, (0, 1, 10): 1}]))
other = [{(0, 0, 3): 1}, {(0, 0, 12): 1},
         {(0, 0, 17): 1, (0, 0, 20): 1, (0, 0, 10): 1}]
validate(other)
assert hilbert(5, 1, other) == [1, 5, 7, 0, 0, 0, 0]
print('Other tuple on five variables:', hilbert(5, 1, other))
print('All expansions, commutation and square-zero tests, sections and dimension identities passed.')
