"""Exact ordered products with a small but positive odd class."""
from itertools import permutations


def sign(p):
    pairs = sum(a > b for j, a in enumerate(p) for b in p[j + 1:])
    return (-1) ** pairs


def test(n, digits):
    group = list(permutations(range(n)))
    m = len(group)
    signs = list(map(sign, group))
    index = {p: i for i, p in enumerate(group)}
    table = [[index[tuple(h[x] for x in g)] for g in group] for h in group]
    N = 10**digits
    assert N >= n

    def F(i, j):
        return [n * (g[j] == i) - 1 for g in group]

    def law(i, j):
        # Integer weights with denominator m*N.
        w = [N + (N - 1) * s + f for s, f in zip(signs, F(i, j))]
        assert sum(w) == m * N and min(w) == 0
        assert sum(x for x, s in zip(w, signs) if s < 0) == m // 2
        assert sum(x*x for x in w) == m * (2*N*N - 2*N + n) <= 2*m*N*N
        return w

    def raw_product(a, b):
        # Actual multiplication of every ordered pair.
        raw = [0] * m
        for x, row in zip(a, table):
            for y, target in zip(b, row):
                raw[target] += x*y
        return raw

    def convolution(a, b):
        raw = raw_product(a, b)
        assert all(z % m == 0 for z in raw)
        return [z // m for z in raw]

    assert raw_product(law(0, 1), law(1, 2)) != raw_product(law(1, 2), law(0, 1))
    prod = law(0, 1)
    failures = 0
    for k in range(2, 51):
        prod = convolution(prod, law((k-1) % n, k % n))
        D, B = N**k, (N-1)**k
        assert min(prod) > 0 and sum(prod) == m*D
        odd = sum(x for x, s in zip(prod, signs) if s < 0)
        assert 2*odd == m*(D-B)
        assert (D-B)*N <= k*D
        assert prod == [D + B*s + f for s, f in zip(signs, F(0, k % n))]
        # Absolute signed error is |x-base|/D, relative is |x-base|/base.
        # Each step has signed error exactly (n-1)/N.
        too_strong = False
        for x, s in zip(prod, signs):
            base = D + B*s
            err = abs(x-base)
            assert err <= (n-1)**k
            assert err*N**(k-1) <= base*(n-1)**(k-1)
            if s < 0 and err*D > base*(n-1)**k:
                too_strong = True
        failures += too_strong
    assert failures == 49
    print(f"S{n} d=10^-{digits}, all prefixes 2..50 and all {m} targets pass both bounds")
    print(f"  0 < final odd mass <= 25/10^{digits}, relative error exceeds eps^k on {failures} prefixes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for degree in (3, 4, 5):
        test(degree, 60)
