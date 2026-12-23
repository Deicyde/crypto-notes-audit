"""Exact sample counts and finite tests for the growing-width construction."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def draw_count():
    # The two unsigned variable placements each allow four signed sets.
    # Forget the placement only after giving both copies their full mass.
    ways = Counter({0: 1})
    for _ in range(8):
        nxt = Counter()
        for mask, weight in ways.items():
            for placement in range(2):
                for signs in range(4):
                    nxt[mask | (1 << signs)] += weight
        ways = nxt
    assert sum(ways.values()) == 8**8
    for mask in range(16):
        # Sign pair i is satisfied if at least one bit of the assignment
        # agrees with i. Each pair excludes exactly its complement.
        satisfiable = any(all((x ^ i) != 3 for i in range(4) if mask >> i & 1)
                          for x in range(4))
        assert satisfiable == (mask != 15)
    onto = sum((-1)**i * comb(4,i) * (4-i)**8 for i in range(5))
    assert ways[15] == 2**8 * onto == 10450944
    assert Fraction(ways[15], 8**8) == Fraction(5103, 8192)
    assert 2**2 * 2 == 8 == 2**2 * 2 * 1
    assert 27 <= 2**5
    print("n=k=2, m=8: total draws", 8**8, "unsatisfiable", ways[15])
    print("Unsatisfiable and no short refutation: formal 0, distinct hypotheses 5103/8192")


def line(signs):
    # A left block (P or P), followed by a recursively encoded suffix.
    atom = (len(signs), signs[0])
    return (atom,) if len(signs) == 1 else (atom, atom) + line(signs[1:])


def cost(disjuncts):
    return sum(1 + (not sign) for _,sign in disjuncts) + len(disjuncts) - 1


def check_width(k):
    # For k >= 3 choose the exact quadratic parameters n=2^k, m=n^2.
    n = 1 << k
    m = n*n
    assert 2**k*n <= m <= 2**k*n*k
    rows = {signs: line(signs) for signs in product((False, True), repeat=k)}
    for signs, row in rows.items():
        assert set(row) == set(zip(range(k, 0, -1), signs))
    count, symbols = 1, 1  # include final 0
    for r in range(k, 0, -1):
        assert len(rows) == 2**r and max(map(cost, rows.values())) == 6*r - 4
        count += len(rows)
        symbols += sum(map(cost, rows.values()))
        if r == 1:
            assert set(rows.values()) == {((1, False),), ((1, True),)}
            break
        suffixes = {}
        for rest in product((False, True), repeat=r-1):
            left, right = rows[(True,)+rest], rows[(False,)+rest]
            assert left[:2] == ((r, True),)*2 and right[:2] == ((r, False),)*2
            assert left[2:] == right[2:] == line(rest)
            suffixes[rest] = left[2:]
        rows = suffixes
    assert count == 2**(k+1)-1
    assert symbols <= 1+(count-1)*(6*k-4) <= n**5
    print(f"k={k}, n={n}, m={m}, elimination proof lines={count}, symbols={symbols}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for these checks.")
    draw_count()
    for k in (2,3,4,6,8,10,12):
        check_width(k)
