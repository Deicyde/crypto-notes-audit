"""Independent integer checks of the small-dimension argument in Boolean.md."""
from math import comb


def first_six(n, m):
    # Multiply by (1+z^2)^m and solve for the coefficients in increasing order.
    h = []
    for e in range(6):
        h.append(comb(n, e) - sum(comb(m, j) * h[e-2*j] for j in range(1, e//2+1)))
    assert h[:2] == [1, n]
    assert h[2:4] == [comb(n, 2)-m, comb(n, 3)-m*n]
    assert h[4] == comb(n, 4)-m*comb(n, 2)+comb(m+1, 2)
    return h


# For m >= C(n,2), the prediction already stops in degree two.
checked = 0
ranks = 0
for n in range(1, 16):
    a = comb(n, 2)
    for m in range((n+1)//2, a):
        h = first_six(n, m)
        checked += 1
        assert min(h) <= 0
        if min(h[:5]) > 0:
            for s in range(m+1):
                ranks += 1
                assert comb(n, 4)-s*a+comb(s+1, 2) >= h[4]
print("Parameter pairs below the automatic cutoff for n=1..15:", checked)
print("Generator ranks checked when degree four survives:", ranks)
print("n=12, m=6:", first_six(12, 6))
survivors = [m for m in range(8, comb(16, 2)) if min(first_six(16, m)) > 0]
assert survivors == [8, 9]
for m in survivors:
    print(f"n=16, m={m} still needs degree five:", first_six(16, m))


# Binary multiplication by the example quadric. Each input and output
# monomial is encoded by a 12-bit variable mask.
def quotient(e):
    pivots = {}
    for u in range(1 << 12):
        if u.bit_count() != e-2:
            continue
        col = 0
        for i in range(0, 12, 2):
            pair = 3 << i
            if not (u & pair):
                col ^= 1 << (u | pair)
        while col:
            k = col.bit_length()-1
            if k not in pivots:
                pivots[k] = col
                break
            col ^= pivots[k]
    return comb(12, e) - len(pivots)


observed = [quotient(e) for e in range(13)]
assert observed == [1, 12, 65, 208, 430, 584, 494, 208, 65, 12, 1, 0, 0]
print("One quadric in twelve variables, degrees 0..12:", observed)
for m in [1, 6]:
    expected = []
    for e in range(13):
        expected.append(comb(12, e)-sum(comb(m, j)*expected[e-2*j] for j in range(1, e//2+1)))
    stop = next(e for e, val in enumerate(expected) if val <= 0)
    failures = [e for e in range(stop) if observed[e] < expected[e]]
    assert failures == ([10] if m == 1 else [])
    print(f"Same quotient with m={m}, cutoff {stop}, failures {failures}")
