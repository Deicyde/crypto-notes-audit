"""An exact test on a legal grid, plus integer checks of the growth estimates."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt, prod


def squared(x, y):
    return sum((i - j) ** 2 for i, j in zip(x, y))


def actual():
    # delta=49/50, kappa=49/100. Strictly between 16 and 17 before rounding.
    assert 16**49 < 2**200 < 17**49
    q, m = 17, 4
    n = q**m - 1
    assert q**(m-1) <= n < q**m and 1 < Fraction(49*m, 100) < 2
    expected = m * (q*q - 1) // 6
    assert expected == 192 and Fraction(49*m, 200) < 1
    grid = list(product(range(q), repeat=m))
    full = len(grid)
    neighbours = [[] for _ in grid]
    for i, u in enumerate(grid):
        for j, z in enumerate(reversed(u)):
            if z:
                neighbours[i].append(i - q**j)
            if z < q-1:
                neighbours[i].append(i + q**j)
    assert max(map(len, neighbours)) == 8
    # Restrict to all but the last point. Inspect every remaining ordered pair
    # with the middle sum. A complete batch cannot have any different sum.
    candidates = [(i, full-1-i) for i in range(1, n)]
    shell = [(i, j) for i, j in candidates if squared(grid[i], grid[j]) == expected]
    assert shell and all(tuple(a+b for a, b in zip(grid[i], grid[j])) == (16,)*m
                         for i, j in shell)
    print("delta=49/50 q=17 m=4 n=83520 omitted=(16,16,16,16)")
    print("All middle-sum pairs:", len(candidates), "dropped:", len(shell))
    for name, order in (("forward", range(full)), ("reverse", reversed(range(full))),
                        ("stride", ((i*7919+113) % full for i in range(full)))):
        color = [0] * full
        seen = bytearray(full)
        for i in order:
            assert not seen[i]
            seen[i] = 1
            taken = {color[j] for j in neighbours[i]}
            color[i] = next(x for x in range(len(taken)+1) if x not in taken)
        assert all(seen)
        assert all(color[i] != color[j] for i in range(full) for j in neighbours[i])
        batches = defaultdict(list)
        for i, j in shell:
            batches[color[i]].append((grid[i], grid[j]))
        crossed = involved = 0
        for pairs in batches.values():
            sizes = Counter(u[1:] for u, v in pairs)
            involved += sum(z for z in sizes.values() if z > 1)
            for u, v in pairs:
                for x, y in pairs:
                    if u == x:
                        assert v == y
                        continue
                    assert v != y and squared(u, x) >= 2
                    assert squared(u, y) + squared(u, x) == expected
                    assert squared(u, y) <= expected - 2
                    crossed += 1
        assert involved > 0
        print(name, "colors:", len(set(color)), "batch sizes:",
              sorted(map(len, batches.values())), "pairs with a repeated suffix:", involved,
              "ordered cross terms checked:", crossed)


def numbers():
    for q in [2, 3, 5, 17, 23, 32, 64, 256, 1024, 4096]:
        t = 10000*q+1
        a = [min(i+1, 2*q-1-i) for i in range(2*q-1)]
        assert sum(a) == q*q and 3*sum(c*c for c in a) == 2*q**3+q
        x = sum(isqrt(t*t*i)+1 for pair in ((j, j+1) for j in range(q)) for i in pair)
        assert (200*x)**2 <= 267**2*t*t*q**3
    for q in range(2, 6):
        for m in range(1, 5):
            grid = list(product(range(q), repeat=m))
            # Multiplicities of coordinate sums and total energy in the full grid.
            c = [min(i+1, 2*q-1-i) for i in range(2*q-1)]
            totals = Counter(tuple(i+j for i, j in zip(u, v)) for u in grid for v in grid)
            assert all(z == prod(c[t] for t in s) for s, z in totals.items())
            assert sum(z*z for z in totals.values()) == ((2*q**3+q)//3)**m
    ratio = (Fraction(101*61, 100*36*4) * Fraction(267, 200))**2 * 3
    assert ratio < Fraction(49, 50)
    gap = (Fraction(4*36, 2*61))**4 * Fraction(4, 3)**3 / 3
    assert gap > Fraction(11, 10)**4
    print("Digit and product counts matched. Squared rate:", ratio)
    print("Fourth power of the batch-count ratio base lower bound:", gap)


def all_parameters():
    # For each q use a rational lower bound on kappa. Raise both
    # sides of the ratio test to q times its denominator.
    for q in range(17, 64):
        lower = max(Fraction(u, v) for v in range(1, 101) for u in range(1, v+1)
                    if q**u <= 4**v)
        u, v = lower.numerator, lower.denominator
        h, l = q*v, (q+2)*u
        a = Fraction(3*q*q, 2*q*q+1)
        b = Fraction(2*q-1, q)*Fraction(61, 36)*Fraction(1001, 1000)
        assert l < h and q**l * a**(h-l) > b**h * 3**(u*q)
        assert (q+2)*(q-1)**2 < q**3
    assert 63**7 > 4**20
    assert 4**20 * Fraction(149, 100)**13 > (Fraction(1001, 1000)*2*Fraction(61, 36))**20 * 3**7
    print("Base ratio > 1001/1000 for 17..63 individually and via a common bound for q >= 64.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions are required")
    actual()
    numbers()
    all_parameters()
