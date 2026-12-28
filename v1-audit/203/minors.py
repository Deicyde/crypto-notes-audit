"""Check the two pairing minors on every field value at small parameters."""
from fractions import Fraction
from itertools import permutations
from math import prod


def check(e, reduction, D, K):
    m, h, q = D + 1, K // 2 - 1, 1 << e
    s = 2 * h + D
    assert m * s <= e and K % 2 == 0 and K // 2 >= D

    def shift(x):
        return ((x << 1) % q) ^ (reduction if (x >> (e - 1)) else 0)

    powers = [1]
    for _ in range(1, q - 1):
        powers.append(shift(powers[-1]))
    # A full cycle of the indeterminate certifies the field and a generator.
    assert shift(powers[-1]) == 1 and len(set(powers)) == q - 1
    logs = {x: i for i, x in enumerate(powers)}
    assert 0 not in logs

    def mul(x, y):
        if not x or not y:
            return 0
        return powers[(logs[x] + logs[y]) % (q - 1)]

    def determinant(A):
        result = 0
        for p in permutations(range(m)):
            term = 1
            for i in range(m):
                term = mul(term, A[i][p[i]])
            result ^= term
        return result

    def minor(U, V):
        def pair(u, v):
            out = 0
            for x, y in zip(u, v):
                out ^= mul(x, y)
            return out
        return determinant([[pair(u, v) for v in V] for u in U])

    def bits(y):
        a = []
        for _ in range(s):
            a.append(y & 1)
            y = shift(y)
        return tuple(a)

    bits_of = [bits(y) for y in range(q)]
    scale = [powers[i*s] for i in range(m)]
    seen = set()
    binary = field = 0
    for x in range(q):
        Y = [mul(c, x) for c in scale]
        B = tuple(bits_of[y] for y in Y)
        seen.add(B)
        rows = [[prod(b[:h]) * (1 if i == 0 else b[2*h+i-1]) for b in B]
                for i in range(m)]
        cols = [[prod(b[h:2*h]) * (1 if i == 0 else b[2*h+i-1]) for b in B]
                for i in range(m)]
        binary += minor(rows, cols)
        V = [[1] * m]
        for _ in range(D):
            V.append([mul(y, v) for y, v in zip(Y, V[-1])])
        d = minor(V, V)
        assert bool(d) == bool(x)
        field += bool(d)
    assert len(seen) == 2**(m*s)
    p = prod(1 - Fraction(1, 2**j) for j in range(1, D+1)) / 2**(m*2*h)
    assert binary == q * p and field == q-1
    print(f"D={D} K={K} e={e} patterns={len(seen)} "
          f"binary={binary}/{q} field={field}/{q}")


if __name__ == "__main__":
    check(7, 0b11, 1, 4)
    check(13, 0b11011, 2, 4)
    check(17, 0b1001, 1, 8)
