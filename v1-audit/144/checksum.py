"""Finite checks for the checksum and separation arguments in Checksum.md."""
from itertools import combinations, product
from math import comb


def xor_tuples(x, y):
    return tuple(a ^ b for a, b in zip(x, y))


def check(triples):
    a, b, c = zip(*triples)
    return b + tuple(z ^ a[-1] for z in a[:-1]) + tuple(z ^ c[-1] for z in c[:-1])


def checksum(j):
    t = j + 1
    kernel = []
    for v in product(tuple(product(range(2), repeat=3)), repeat=t):
        if not any(check(v)):
            kernel.append(v)
    assert len(kernel) == 4
    assert all(len(set(v)) == 1 for v in kernel)
    weights = sorted(sum(sum(row) for row in v) for v in kernel)
    assert weights == [0, t, t, 2*t]
    assert all(sum(any(block) for block in v) > j for v in kernel if any(map(any, v)))
    # The mask has two bits per block. Use each masked input once, since
    # translating the mask by any fixed input just permutes its values.
    def masked(x):
        return tuple((a, b, a*b) for a, b in zip(x[::2], x[1::2]))
    directions = list(product(range(2), repeat=2*t))
    counts = {}
    for d in directions[1:]:
        misses = 0
        for w in directions:
            diff = xor_tuples(w, d)
            misses += check(masked(w)) == check(masked(diff))
        if misses:
            counts[d] = misses
    assert counts == {(1, 0)*t: 2**(2*t-j)}
    print('j', j, 'nonzero kernel weights', weights[1:], 'misses by direction', counts)


def reduced():
    # n=6, j=2, p=3, l=2. A reduced model of the mask and test stages.
    # H records every linear and quadratic monomial on the quotient by d.
    d = 0b010101
    def bits(x):
        return tuple((x >> i) & 1 for i in range(6))
    def key(x):
        a, b, c, e, f, g = bits(x)
        z = (a ^ f, c ^ f, b, e, g)
        return z + tuple(i*j for i, j in combinations(z, 2))
    def mask(K):
        a, c, b, e, g = K[:5]
        # Each bit is linear in H, hence a projection of (1,H,H^2).
        # (a OR c, b OR e) vanishes on precisely two quotient points.
        return (0, b ^ g ^ (a ^ c ^ K[5]), 0, e ^ g ^ (b ^ e ^ K[12]), 0, 0)
    def S(x, w):
        t = xor_tuples(bits(x), w)
        return check(tuple((a, b, t[i*2]*t[i*2+1])
                           for i, (a,b) in enumerate(zip(bits(x)[::2], bits(x)[1::2]))))
    def digest(x):
        return key(x), S(x, mask(key(x)))
    points = range(64)
    same = set()
    for x in points:
        for delta in range(1, 64):
            w = mask(key(x))
            if S(x, w) == S(x ^ delta, w):
                assert delta == d and digest(x) == digest(x ^ delta)
                same.add(x)
    assert len(same) == 4 and len({key(x) for x in same}) == 2
    planes = {tuple(sorted((x,x^u,x^v,x^u^v)))
              for x in points for u,v in combinations(range(1,64), 2)}
    tests = [E for E in planes if len({key(x) for x in E}) == 4]
    assert all(len(set(E) & same) <= 2 for E in tests)
    E = min(E for E in tests if len(set(E) & same) == 2)
    # Interpolation on distinct digest values makes their output bits uniform.
    values = list({digest(x ^ shift) for x in E for shift in (0, d)})
    assert len(values) == 6
    failed = 0
    for output in product(range(2), repeat=len(values)):
        f = dict(zip(values,output))
        failed += len({f[digest(x)] ^ f[digest(x ^ d)] for x in E}) == 1
    assert failed == 16
    print('n=6 planes', len(planes), 'tests for d', len(tests), 'maximum misses 2',
          'example', E, 'constant derivative outputs', failed, 'of', 2**len(values))


def balls():
    # Check the translated quartic interpolation matrix in small dimensions.
    for l in range(5, 10):
        ball = [i for i in range(1 << l) if i.bit_count() <= 4]
        for shift in (0, 1, 21, (1 << l)-1):
            reduced_rows = {}
            for u in ball:
                x = u ^ shift
                row = sum(1 << j for j, v in enumerate(ball) if x & v == v)
                while row.bit_length() in reduced_rows:
                    row ^= reduced_rows[row.bit_length()]
                assert row
                reduced_rows[row.bit_length()] = row
            assert len(reduced_rows) == sum(comb(l, i) for i in range(5))
    print('20 translated quartic interpolation matrices invertible')


def sizes(t):
    # n=2^(100t), so all powers are exact integers.
    n, k = 2**(100*t), 2**(98*t)
    m = n // 2
    s, h, l, p, j, c, u = (2**(4*t), 7*2**(97*t), 110*t, 2**(90*t),
                           2**(11*t), 2**(12*t), 3*2**(55*t))
    r = (n + 2**(99*t-1) + s - 1)//s
    assert 2*h + h*(2*l+4) <= k
    assert 2*(r*s*h - n*h - 2*r*r*s) > 2*r*s*(l+1)
    assert l + comb(l,2) <= s and l+2*(j+1) <= n
    assert (7*m+1).bit_length()*j + 3*j+1 < c
    assert n*(l+2)+p < 2**l and 2*2**l <= u**2
    assert s*r + p*s**2 + m + (2*u+1)*(s+c)**2 <= 3*m + 2**(99*t)
    D = sum(comb(l,i) for i in range(5))
    B = (p-1)//D
    assert D*(p-1) < 2**l
    assert B+1 - (2*p).bit_length() >= B//2 > 0
    tests = n*(l+2)+l*p
    assert tests+3 < j*(B//2) and l+3 < j
    print('n=2^%d all integer margins passed, block count bit length %d' % (100*t, B.bit_length()))


for j in (2, 3):
    checksum(j)
reduced()
balls()
for t in (64, 80, 100, 200):
    sizes(t)
