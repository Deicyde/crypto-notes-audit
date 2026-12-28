"""Small exhaustive instances and direct tests of the pinned construction."""
from itertools import product
from math import factorial
from random import Random


def rank(rows):
    pivots = {}
    for row in rows:
        r = set(row)
        while r:
            j = max(r)
            if j not in pivots:
                pivots[j] = r
                break
            r ^= pivots[j]
    return len(pivots)


def stride(d, layer):
    return 2**(d*(layer//(d*d)) + layer%(d*d)//d) * 3**(layer%(d*d)%d)


def graph(n):
    k = (n.bit_length()-1).bit_length()-1
    g = 42*(k+1)**2
    N = n//(3*g)
    lengths = [1 << a for a in range(k+1)]

    def adjacent(i, j):
        c, cp = i//6, j//6
        dist = abs(c-cp)
        return any(dist <= 1 or dist == m or dist == m*stride(d, c%m)
                   for d in lengths for m in lengths)

    return g, [[j for j in range(N) if adjacent(i, j)] for i in range(N)]


def matrix(n, g, E, u):
    """Direct row construction. Mask bits are applied by symmetric difference."""
    cols = [0]*n
    for k in range(n):
        i, a = divmod(k//3, g)
        if i >= len(E):
            row = set()
        elif k%3 == 0:
            row = {k+1}
        elif k%3 == 1:
            row = {k+1} if a+1 == g else {k-1, k+2}
        else:
            row = {k}
            if a:
                row.add(k-3)
            for j in E[i]:
                if sum(t < j for t in E[i]) == a:
                    b = sum(t < i for t in E[j])
                    row.add(3*(g*j+b)+1)
        if u[k]:
            row ^= {k}
        assert len(row) <= 3
        for j in row:
            cols[j] += 1
        yield row
    assert max(cols, default=0) <= 3


def compressed(n, g, E, u):
    N = len(E)
    B = [set() for i in range(N)]
    ro, co = set(), set()
    # First blocked port in each chain. A sentinel g means unblocked.
    left, right = [], []
    for i, neighbors in enumerate(E):
        assert neighbors == sorted(set(neighbors)) and len(neighbors) <= g
        assert all(i in E[j] for j in neighbors)
        start = 3*g*i
        left.append(next((a for a in range(g)
                          if u[start+3*a] and u[start+3*a+1]), g))
        right.append(next((a for a in range(g) if u[start+3*a+2]), g))
        smaller = sum(t < i for t in neighbors)
        if left[i] >= smaller:
            co.add(i)
        if right[i] >= smaller:
            ro.add(i)
        if right[i] == g and left[i] == g-1:
            B[i].add(i)
    for i, neighbors in enumerate(E):
        for a, j in enumerate(neighbors):
            b = E[j].index(i)
            if a <= right[i] and b <= left[j] and u[3*(g*j+b)]:
                B[i] ^= {j}
        assert all((i in ro if i <= j else j in co) for j in B[i])
    r = rank(B)
    assert r <= len(ro)+len(co)
    return N-r+u[3*g*N:].count(0)


def check(n, g, E, u):
    assert len(u) == n
    nullity = n - rank(matrix(n, g, E, u))
    assert nullity == compressed(n, g, E, u)
    return nullity


for w in [1, 2]:
    M = 1 << w
    keys = list(product(range(M), repeat=M))
    injective = [k for k in keys if len(set(k)) == M]
    assert len(injective) == factorial(M) <= M**M//(2**(M//2))
    for k in injective:
        for payload in keys:
            out = [payload[k.index(j)] for j in range(M)]
            assert all(out[k[i]] == payload[i] for i in range(M))
            assert (not any(out)) == (not any(payload))
    print(f'sort w={w} distinct={len(injective)}/{len(keys)} zero-correct-on-promise=1/{len(keys)}')

for g, tail, E in [(1, 0, [[1], [0], []]), (2, 1, [[0,1], [0,1]]),
                    (2, 0, [[1], [0]])]:
    n = 3*g*len(E)+tail
    good = sum(check(n, g, E, u) == 0 for u in product([0,1], repeat=n))
    assert good % 2 == 1
    print(f'toy E={E} g={g} tail={tail} invertible={good}/{2**n}')

rng = Random(139)
for n in [2048, 4096, 16384, 65536]:
    g, E = graph(n)
    active = 3*g*len(E)
    witness = [0]*active + [1]*(n-active)
    for i, neighbors in enumerate(E):
        witness[3*(g*i+neighbors.index(i))] = 1
    assert check(n, g, E, witness) == 0
    checks = [check(n, g, E, [b]*n) for b in [0,1]]
    for _ in range(3):
        checks.append(check(n, g, E, [rng.getrandbits(1) for _ in range(n)]))
    print(f'construction n={n} g={g} N={len(E)} self-loop invertible; nullities(zeros,ones,3 samples)={checks}')

for h in range(1, 7):
    tested = 0
    for c in range(1 << (2*h)):
        offsets = set()
        for a in range(h):
            if not (c >> a) & 1:
                continue
            for b in range(h, 2*h):
                d, m = 1 << a, 1 << b
                delta = m * stride(d, c%m)
                assert delta == 2**(b+c%m//d) * 3**(c%d)
                assert delta not in offsets
                offsets.add(delta)
                tested += 1
        assert len(offsets) == h*bin(c%(1 << h)).count('1')
    print(f'strides h={h} cells={1 << (2*h)} tested={tested}')
