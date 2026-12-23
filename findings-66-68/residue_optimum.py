"""Exact independent checks for Note 207. Standard library only."""
from fractions import Fraction
from itertools import product
from math import comb, gcd


def degree(values, p=2):
    """Möbius inversion by forward differences of the weight truth table."""
    answer = 0  # degree bound for the zero polynomial
    row = list(values)
    for j in range(len(row)):
        if row[0] % p:
            answer = j
        row = [(b - a) % p for a, b in zip(row, row[1:])]
    return answer


def degrees():
    digits = middle = odd = 0
    for d in [1, 2, 4, 8, 16, 32]:
        for n in range(4 * d + 1):
            m = (n + 2 - d) // 2
            table = [(w // d - (w - m) // d) % 2 for w in range(n + 1)]
            assert degree(table) == (d - gcd(d, m) if n >= d - 1 else 0)
            digits += 1
            central = [w for w in range(n + d + 1) if abs(n - 2 * w) < d]
            for r in range(3):
                selected = {w % d for w in central if w % 3 == r}
                table = [int(w % d in selected) for w in range(n + 1)]
                if n < d - 1:
                    expected = max(0, n - int((n + r) % 3 == 0))
                else:
                    expected = d - gcd(d, len(selected))
                assert degree(table) == expected
                middle += 1
    for p, q in [(3, 3), (5, 5), (7, 7), (3, 9), (11, 11),
                 (5, 25), (3, 27), (7, 49), (3, 81)]:
        for n in range(3 * q + 1):
            excess = [0] * q
            for w in range(n + 1):
                excess[w % q] += (-1)**w * comb(n, w)
            table = [int(excess[w % q] < 0) for w in range(n + 1)]
            assert degree(table, p) == min(n, q - 1)
            nearest_odd = {w % q for w in range(1, n + 1, 2)
                           if abs(n - 2 * w) < q}
            assert table == [int(w % q in nearest_odd) for w in range(n + 1)]
            odd += 1
    print(f"exact degrees verified: digit stripe {digits}, central guess {middle}, odd majority {odd}")


def conditioning():
    count = 0
    for n in range(3, 304, 6):
        totals = [0] * 3
        ones = [0] * 3
        for w in range(n + 1):
            totals[w % 3] += comb(n, w)
            ones[w % 3] += (w % 2) * comb(n, w)
        rates = [Fraction(o, t) for o, t in zip(ones, totals)]
        gap = abs(rates[1] - rates[2])
        joint = Fraction(abs(ones[1] - ones[2]), 2**n)
        rho_sq = Fraction(3, 4)**n
        assert totals[1] == totals[2] == (2**n + 1) // 3
        assert gap**2 == 3 * rho_sq / (1 + Fraction(1, 2**n))**2
        assert gap**2 > Fraction(16, 9) * rho_sq
        assert joint**2 == rho_sq / 3
        if n == 3:
            print(f"parity n=3: class sizes {totals}, ones {ones}, conditional gap {gap}, joint gap {joint}")
        count += 1
    print(f"parity n=3,9,...,303: {count} exact conditional counterexamples")


def bins(n, d):
    """Accumulate binomial weights in Z[omega], using omega^2 = -1-omega."""
    xy = [[0, 0] for _ in range(d)]
    coefficient = 1
    for w in range(n + 1):
        a, b = ((1, 0), (0, 1), (-1, -1))[w % 3]
        xy[w % d][0] += coefficient * a
        xy[w % d][1] += coefficient * b
        coefficient = coefficient * (n - w) // (w + 1)
    return xy


def score(xy, truth):
    """4^n times squared correlation, an integer."""
    a, b = [sum((-1)**bit * t for bit, t in zip(truth, col))
            for col in zip(*xy)]
    return a*a - a*b + b*b


def squares(d):
    k = (d + 1) // 3
    return [tuple(int((s - k*w) % d >= d//2) for w in range(d))
            for s in range(d)]


def symmetric():
    xy = bins(3, 4)
    values = [(degree(t), score(xy, t)) for t in product(range(2), repeat=4)]
    best = [max(v for degree_bound, v in values if degree_bound <= j)
            for j in range(4)]
    assert best == [1, 27, 27, 31]
    print(f"D=4 n=3: best symmetric squared scores * 4^n at degrees 0..3 = {best}")
    for d, n in [(2, 8), (4, 64), (8, 512), (16, 2048)]:
        xy = bins(n, d)
        waves = squares(d)
        assert all(degree(t) == d // 2 for t in waves)
        # Global sign is immaterial. Keep zero as the output at weight zero.
        top = -1
        winners = []
        for tail in product(range(2), repeat=d-1):
            t = (0,) + tail
            value = score(xy, t)
            if value > top:
                top, winners = value, [t]
            elif value == top:
                winners.append(t)
        assert all(t in waves for t in winners)
        print(f"D={d} n={n}: {2**(d-1)} complementary pairs tested, {len(winners)} winning pair(s), all square waves")
    winners = [s for s in range(32) if 13 * (2*s+1) % 32 in (1, 31)]
    assert winners == [2, 13, 18, 29]
    waves = squares(32)
    assert all(degree(t) == 16 for t in waves)
    for n in [64, 1024, 8192]:
        xy = bins(n, 32)
        scores = [score(xy, t) for t in waves]
        assert [s for s, v in enumerate(scores) if v == max(scores)] == winners
        print(f"D=32 n={n}: direct integer scores of all 32 shifts give {winners}")


def million():
    n = 1_000_000
    distance = lambda j: min((32 - 3*j) % 96, (3*j - 32) % 96)
    odd_modes = sorted((distance(j), j, (3*j) % 32) for j in range(1, 32, 2))
    assert odd_modes[:3] == [(1, 11, 1), (5, 9, 27), (7, 13, 7)]
    assert n % 64 == 0
    # For log(2)<7/10 use the first four terms of exp(7/10).
    t = Fraction(7, 10)
    assert 1 + t + t**2/2 + t**3/6 > 2
    assert n >= 2 * 32**2 * 5 * t
    exponent = Fraction(12 * n * 3**2, 96**2)  # strict lower bound using pi>3
    assert exponent > 16004 * t
    assert 15 < 2**4 and 224 * 64 < 2**16004
    print(f"million-bit analytic certificate: first three (distance, j, 3j mod 32) = {odd_modes[:3]}")
    print(f"exponent > {exponent} > 16004 log(2), normalized remainder < 2^-16000")


if __name__ == "__main__":
    degrees()
    conditioning()
    symmetric()
    million()
