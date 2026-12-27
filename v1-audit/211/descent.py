"""Exact coefficient check of the scalar descent example, using Python integers."""

from collections import Counter
from fractions import Fraction
from itertools import product
from functools import reduce
from operator import xor


def binary_rank(rows):
    pivots = {}
    for a in rows:
        while a:
            i = a.bit_length() - 1
            if i not in pivots:
                pivots[i] = a
                break
            a ^= pivots[i]
    return len(pivots)


def check(c):
    # t^c + t^(c/2) + 1 has precisely the primitive N-th roots for
    # N = 3c/2 = 3 or 27. Their Frobenius orbits have length c.
    n = 3 * c // 2
    assert n in (3, 27)
    assert len({pow(2, i, n) for i in range(c)}) == c
    assert pow(2, c, n) == 1

    def monomial(e):
        e %= n
        if e < c:
            return 1 << e
        return (1 << (e - c)) ^ (1 << (e - c // 2))

    # Independent polynomial arithmetic, with the modulus written explicitly.
    def mul(u, v):
        result = 0
        while v:
            if v & 1:
                result ^= u
            v >>= 1
            u <<= 1
            if u >> c:
                u ^= (1 << c) | (1 << (c // 2)) | 1
        return result

    def orbit(u):
        result = []
        for _ in range(c):
            result.append(u)
            u = mul(u, u)
        return result

    # Images under the c Frobenius maps of each monomial in the basis.
    powers = [[monomial(e << j) for j in range(c)] for e in range(n)]
    trace = [reduce(xor, row) for row in powers]
    assert set(trace) == {0, 1} and trace[0] == 0
    assert binary_rank([row[1] for row in powers[:c]]) == c

    # Coefficients of T and the c rank-one terms on basis triples.
    images = [orbit(1 << i) for i in range(c)]
    recovered = 0
    for a, b, d in product(range(c), repeat=3):
        terms = [mul(mul(u, v), w) for u, v, w in zip(images[a], images[b], images[d])]
        total = trace[(a + b + d) % n]
        assert terms == powers[(a + b + d) % n]
        assert reduce(xor, (u & 1 for u in terms)) == total
        assert trace[0] * total == 0
        recovered += total
    assert recovered > 0

    # Check the bilinear matrix at x = 1 for T and each projected term.
    def rank(values):
        return binary_rank(sum(values[(a + b) % n] << b for b in range(c))
                           for a in range(c))

    projected = [rank([row[j] & 1 for row in powers]) for j in range(c)]
    assert rank(trace) == c and projected == [c] * c
    print(f"c={c}: {c**3} coefficient triples, {recovered} ones. "
          f"Trace(1)=0. Rank at x=1: {c} for T and all {c} projected terms.")

    if c != 2:
        return

    # Over F4 enumerate every input of the extended trilinear form in
    # diagonal coordinates. A nontrivial character is a nonzero bit parity.
    vectors = list(product(range(4), repeat=c))
    counts = Counter(reduce(xor, (mul(mul(a, b), d) for a, b, d in zip(x, y, z)))
                     for x, y, z in product(vectors, repeat=3))
    size = sum(counts.values())
    bias = Fraction(counts[0] - counts[1], size)
    means = [Fraction(sum(num * (-1)**bin(u & mask).count("1")
                          for u, num in counts.items()), size) for mask in range(1, 4)]
    zero = sum(all(mul(a, b) == 0 for a, b in zip(x, y))
               for x, y in product(vectors, repeat=2))
    assert [bias, Fraction(zero, len(vectors)**2)] + means == [Fraction(7, 16)**2] * 5
    print(f"F4: {size} triples. Bias, zero contraction, all 3 character means: {bias}.")


for degree in (2, 18):
    check(degree)
