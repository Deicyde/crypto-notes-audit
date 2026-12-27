"""Exact degree-by-degree check of the ten forms in README.md (Python 3.10+)."""
from fractions import Fraction
from math import comb


def rank(rows, prime):
    """Row reduction over Q for prime=0, and over the prime field otherwise."""
    pivots = {}
    for row in rows:
        v = list(row) if prime else list(map(Fraction, row))
        for col, value in enumerate(v):
            if not value:
                continue
            if col not in pivots:
                if prime:
                    inv = pow(value, -1, prime)
                    pivots[col] = [x * inv % prime for x in v]
                else:
                    pivots[col] = [x / value for x in v]
                break
            for j, x in enumerate(pivots[col]):
                v[j] -= value * x
                if prime:
                    v[j] %= prime
    return len(pivots)


def rows_in_degree(degree):
    # First divide by the eight squares. A subset encodes a squarefree monomial.
    basis = [x for x in range(256) if x.bit_count() == degree]
    rows = []
    for x in range(256):
        if x.bit_count() + 2 == degree:
            # Each squarefree extension of x by two distinct variables occurs once.
            rows.append([int(x & y == x) for y in basis])
        if x.bit_count() + 6 == degree and not x & 63:
            # Multiply by the product of the first six variables.
            rows.append([int(x | 63 == y) for y in basis])
    return rows


def raw_series():
    # Compute the numerator and denominator separately, without using the
    # cancellation of the eight square generators or assuming the cutoff.
    terms = [comb(7 + i, 7) for i in range(17)]
    for d in [2] * 9 + [6]:
        for i in range(16, d - 1, -1):
            terms[i] -= terms[i-d]
    return terms


def main():
    raw = raw_series()
    cutoff = next(i for i, c in enumerate(raw) if c <= 0)
    assert cutoff == 5 and raw[12] == 42
    assert raw[:5] == [1, 8, 27, 48, 42]
    print("raw", raw)
    print("cutoff", cutoff)
    matrices = [rows_in_degree(i) for i in range(9)]
    for p, expected in [(0, 42), (2, 43), (3, 50), (5, 42), (7, 42)]:
        quotient = [comb(8, i) - rank(rows, p) for i, rows in enumerate(matrices)]
        assert quotient[4] == expected
        assert all(h >= k for h, k in zip(quotient, raw[:cutoff]))
        print(f"{'Q' if not p else 'F' + str(p):>2}  degrees 0..8", quotient)
    print("All quotient components above degree 8 vanish by the eight squares.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run the checks")
    main()
