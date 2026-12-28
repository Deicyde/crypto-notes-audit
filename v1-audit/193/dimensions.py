"""Independent arithmetic and binary incidence ranks for Note 193."""
from fractions import Fraction as F


def shifts(n, special):
    """Q=2^n. Monomials in the absolute trace of (x + special*x²) y^Q."""
    return [(2**((j + power) % (2*n)), 2**((j+n) % (2*n)))
            for power in range(special+1) for j in range(2*n)]


def rank_formula(n, special):
    m = 2**(2*n-1)
    pairs = shifts(n, special)
    h = max(a for a, b in pairs if b == m)
    k = max(b for a, b in pairs if a == m)
    assert all(a <= h or b <= k for a, b in pairs)
    assert h <= m//2 and k <= m//2
    return h, k, h*(m-k) + k*(m-h)


def rank_direct(n, special):
    """Eliminate the high-high coefficient columns using packed binary rows."""
    m = 2**(2*n-1)
    pairs = shifts(n, special)
    pivots = {}
    for i in range(m):
        for j in range(m):
            col = 0
            for a, b in pairs:
                if i+a >= m and j+b >= m:
                    col ^= 1 << ((i+a-m)*m + j+b-m)
            while col:
                p = col.bit_length() - 1
                if p not in pivots:
                    pivots[p] = col
                    break
                col ^= pivots[p]
    return len(pivots)


for n in range(2, 5):
    for special in (0, 1):
        rank = rank_direct(n, special)
        assert rank == rank_formula(n, special)[-1]
        print(f"q={4**n}, extra coordinate={bool(special)}, direct rank=formula={rank}")

Q = 256
q, m = Q**2, Q**2//2
lower, upper = [], []
for special in (0, 1):
    h, k, rank = rank_formula(8, special)
    axis_count = (sum(m-c-d for c in range(Q) for d in range(Q))
                  if special else sum(m-c for c in range(Q)))
    size = q**(3+special)
    lo, hi = F(axis_count**2, size), F(1, 4) - F(rank, 2*q*q)
    assert F(Q - (5 if special else 2), 4*Q) < lo <= hi < F(1, 4)
    lower.append(lo)
    upper.append(hi)
    print(f"q={q}, extra coordinate={bool(special)}, h={h}, k={k}, quotient rank={rank}")
    print(f"  dim in [{lo*size}, {hi*size}]")
    print(f"  fraction in [{lo}, {hi}] = [{float(lo):.12f}, {float(hi):.12f}]")

def coefficient(bounds):
    return 2*bounds[0] + bounds[1] - F(5, 8)


low, high = map(coefficient, (lower, upper))
assert F(10, 99) < F(1, 9) < F(119, 1024) < low <= high < F(1, 8)
print(f"coefficient in [{low}, {high}] = [{float(low):.12f}, {float(high):.12f}]")
