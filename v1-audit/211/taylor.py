"""Check the Taylor bounds with exact integer counts. No external packages."""
from fractions import Fraction as F
from itertools import product, permutations


def jet_tables():
    # Each row is a truth table on three binary jets with seven bits each.
    count = 1 << 21
    ones = (1 << count) - 1
    bit = [ones // ((1 << (1 << i)) + 1) << (1 << i) for i in range(21)]

    def multiply(a, b):
        out = [0] * 8
        for u in range(1, 8):
            for v in range(1, 8):
                if not (u & v):
                    out[u | v] ^= a[u] & b[v]
        return out

    x, y, z = ([0] + bit[i:i+7] for i in [0, 7, 14])
    xy = multiply(x, y)
    xyz = multiply(xy, z)
    monomials = [x, y, z, xy, multiply(x, z), multiply(y, z), xyz]
    frequencies = {}
    equal = 0
    for polynomial in range(128):
        out = [0] * 8
        for j, row in enumerate(monomials):
            if polynomial >> j & 1:
                out = [a ^ b for a, b in zip(out, row)]
        bad = 0
        for row in out:
            bad |= row
        full = F(count - bad.bit_count(), count)
        top = F(count - out[7].bit_count(), count)
        leading = F(43, 64) if polynomial & 64 else F(1)
        assert 0 < full <= top <= leading
        assert (full == leading) == (polynomial & 63 == 0)
        equal += full == leading
        frequencies[polynomial] = (full, top, leading)
    assert frequencies[8 + 64] == (F(23, 128), F(65, 128), F(43, 64))
    print('binary polynomials', len(frequencies), 'jet triples per polynomial', count, 'equalities', equal)
    print('xy(1+z) full, top, derivative', *frequencies[72])


def rank_count(d):
    # For each x, form every column of multiplication by x on the ideal.
    # Column y=e_S has coefficient x_T at S union T for T disjoint from S.
    terms = 2**d - 1
    counts = {}
    for x in range(2**terms):
        pivots = {}
        for s in range(1, terms+1):
            out = sum(1 << (s | t) for t in range(1, terms+1)
                      if not (s & t) and (x >> (t-1)) & 1)
            while out:
                pivot = out.bit_length()
                if pivot not in pivots:
                    pivots[pivot] = out
                    break
                out ^= pivots[pivot]
        r = len(pivots)
        if x:
            degree = min(t.bit_count() for t in range(1, terms+1) if (x >> (t-1)) & 1)
            assert r >= 2**(d-degree)-1
        counts[r] = counts.get(r, 0) + 1
    p = sum(F(c, 2**(terms+r)) for r, c in counts.items())
    assert 0 < p <= F(2, 2**(2**(d//2)-1))
    if d == 3:
        assert p == F(23, 128)
    print('binary directions', d, 'rank counts', sorted(counts.items()), 'zero probability', p)


def restricted():
    # Three directions, three product blocks. Run through every linear
    # projection onto the tangent hyperplane and every restricted input.
    perms = list(permutations(range(3)))
    checked = 0
    for bits in range(256):
        delta = [1] + [(bits >> i) & 1 for i in range(8)]
        zeros = 0
        for y in product((0, 1), repeat=9):
            for j in (1, 2):
                matrix = [[(y[3*i+j] if i == h else 0) ^
                           (y[0]*delta[3*i+j] if h == 0 else 0) for h in range(3)]
                          for i in range(3)]
                det = sum(matrix[0][p[0]]*matrix[1][p[1]]*matrix[2][p[2]] for p in perms) % 2
                predicted = (y[j] ^ (y[0]*delta[j]))*y[3+j]*y[6+j]
                assert det == predicted
                if j == 1:
                    first = det
            zeros += (first == det == 0)
            checked += 1
        assert F(zeros, 512) == F(7, 8)**2
    print('binary projections', 256, 'restricted inputs per projection', 512, 'comparisons', checked*2)


def actual_sizes():
    for d in range(3, 13):
        q = 4**((d+1)**2)
        b = 3*2**d
        assert d**3 < q and b*2 >= 6*(2**d-1)
        scalar_zero = 1 - F(q-1, q)**d
        assert scalar_zero**3 < F(1, q**2)
        det_zero = 1 - prod_fraction((1-F(1, q**i)) for i in range(1, d+1))
        assert F(1, q) < det_zero < scalar_zero
        if d == 3:
            full = F(q**4+q**3-1, q**7)
            top = F(q**6+q-1, q**7)
            assert F(1, q**3) < full < F(1, q**2) < top < det_zero
        print('d', d, 'Q = 2^', q.bit_length()-1, 'blocks', b, 'retained fraction', F(b-1, b))


def prod_fraction(values):
    out = F(1)
    for x in values:
        out *= x
    return out


if __name__ == '__main__':
    jet_tables()
    for d in (2, 3, 4):
        rank_count(d)
    restricted()
    actual_sizes()
