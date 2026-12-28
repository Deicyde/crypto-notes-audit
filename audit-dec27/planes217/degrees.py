"""Exact Walsh degrees of the products in the two three-dimensional examples."""

from fractions import Fraction
from itertools import product
from math import prod


def check(condition):
    if not condition:
        raise AssertionError("consistency check failed")


def equations(v):
    x, y, z = ((v >> i) & 1 for i in range(3))
    return (x - 2*y, 1 - y - 2*x, 1 - x - 2*(1-y), y - 2*(1-x), 2*z - 1)


def degree(values):
    # Unnormalized Walsh transform, one bit at a time.
    a = values.copy()
    for step in (1, 2, 4):
        for v in range(8):
            if (v & step) == 0:
                x, y = a[v], a[v + step]
                a[v], a[v + step] = x + y, x - y
    return max((v.bit_count() for v, c in enumerate(a) if c), default=0)


def cube_tables(shift):
    return [[[((2*w + 1) if shift else w)**j for j in range(10)]
             for w in equations(v)] for v in range(8)]


def evaluate(powers, k):
    a, b, c, d, e = k
    return [t[0][a]*t[1][b]*t[2][c]*t[3][d]*t[4][e] for t in powers]


def run():
    raw, moved = cube_tables(False), cube_tables(True)
    weights = [1] + [2**j for j in range(9)]
    check(sum(weights) == 512)
    total = positive = formal = cube = shifted = budget = 0
    for k in product(range(10), repeat=5):
        mass = prod(weights[j] for j in k)
        total += mass
        budget += mass * sum(k)
        if k[3] == k[4] == 0:
            formal += mass * sum(k[:3])
        f = evaluate(raw, k)
        if min(k) > 0:
            positive += mass
            check(not any(f))
        g = evaluate(moved, k)
        check(all(g))
        cube += mass * degree(f)
        shifted += mass * degree(g)
    check((total, positive) == (512**5, 511**5))
    check(Fraction(formal, total) == Fraction(3*4097, 512**3))
    check(Fraction(budget, total) == Fraction(5*4097, 512))
    check(49*max(formal, cube) < 3*total <= 49*shifted)
    print("Five height-nine coins, 100000 exponent vectors.")
    print("All exponents positive:", Fraction(positive, total))
    print("Mean exponent sum:", Fraction(budget, total))
    print("Mean formal degree, bisectors and two zero forms:", Fraction(formal, total))
    print("Mean cube degree, tied cover:", Fraction(cube, total))
    print("Mean cube degree, shifted cover:", Fraction(shifted, total))


if __name__ == "__main__":
    run()
