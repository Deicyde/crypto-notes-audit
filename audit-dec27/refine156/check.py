"""Independent finite checks for the unchanged sample and two NP replies.
Python 3.10+. The smaller six- and twelve-block tests concern the logic only.
"""
from itertools import accumulate, product
from math import comb, factorial


def histograms(m, c):
    if c == 1:
        yield (m,)
        return
    for j in range(m + 1):
        for tail in histograms(m - j, c - 1):
            yield (j,) + tail


def multiplicity(hist):
    weight = factorial(sum(hist))
    for j in hist:
        weight //= factorial(j)
    return weight


def row(mask, hist):
    c = len(hist)
    m = sum(hist)
    shifted = [sum(j for r, j in enumerate(hist) if mask >> (r ^ u) & 1)
               for u in range(c)]
    hits, exact = shifted[0], mask.bit_count()
    assert sum(shifted) == m * exact
    flag = any(6 * abs(k - hits) >= m for k in shifted)
    if not flag:
        assert 6 * abs(c * hits - m * exact) < m * c
    for k in shifted:
        if 6 * abs(k - hits) >= m:
            assert (40 * abs(c * hits - m * exact) >= 3 * m * c or
                    120 * abs(c * k - m * exact) >= 11 * m * c)
    return flag, 2 * hits > m, exact


def simulate(rows, c, m, yes, honest):
    # Oracle replies based on all rows. Count only deterministic fallback calls.
    bad = any(r[0] for r in rows)
    reply = any(r[1] for r in rows)
    if not bad:
        assert reply == yes
        return 'good', 0
    calls = 0
    if reply:
        for _, majority, exact in rows:
            calls += m
            if majority:
                calls += c
                if 3 * exact > c:
                    assert yes
                    return 'middle' if 3 * exact < 2 * c else 'strong', calls
                break
    assert calls <= m * len(rows) + c
    if yes:
        assert not rows[honest][1] or any(r[1] and 3 * r[2] <= c for r in rows)
    assert any(3 * r[2] >= 2 * c for r in rows) == yes
    return 'full', calls + c * len(rows)


def exhaustive(ell, m, active):
    c = 2**ell
    w = 2*c - 1
    assert active <= w and m % 6 == 0
    cases = []
    for masks in product(range(2**c), repeat=active):
        honest = next((i for i, v in enumerate(masks) if 3*v.bit_count() >= 2*c), -1)
        if honest < 0 and any(3*v.bit_count() > c for v in masks):
            continue
        cases.append((masks + (0,) * (w - active), honest >= 0, honest))
    masses = dict.fromkeys(('good', 'middle', 'strong', 'full'), 0)
    costs = [0] * len(cases)
    count = 0
    for hist in histograms(m, c):
        rows = [row(mask, hist) for mask in range(2**c)]
        mult = multiplicity(hist)
        count += 1
        for i, (masks, yes, honest) in enumerate(cases):
            branch, calls = simulate([rows[k] for k in masks], c, m, yes, honest)
            masses[branch] += mult
            costs[i] += mult * calls
    assert sum(masses.values()) == len(cases) * c**m
    if m == 144*(ell+2):
        assert max(costs) <= 220 * c**m
    if c == 4:
        assert all(masses.values())
    print(f"ell={ell}, m={m}, active={active}, valid tables={len(cases)}, "
          f"histograms={count}, pairs={len(cases)*count}, branches={sum(v>0 for v in masses.values())}")


def exact_bad_by_zero_count(m):
    # The 00 predicate and its complement. Given j0, sum over j1 and
    # count allowed (j2,j3) by differences of binomial prefix sums.
    t = m // 6
    prefixes = []
    coeffs = [1]
    for _ in range(m + 1):
        prefixes.append([0] + list(accumulate(coeffs)))
        coeffs = [a + b for a, b in zip([0] + coeffs, coeffs + [0])]
    result = []
    for j0 in range(m + 1):
        low, high = max(0, j0 - t + 1), j0 + t - 1
        rem = m - j0
        good = 0
        for j1 in range(low, min(rem, high) + 1):
            k = rem - j1
            lo, hi = max(low, k - high), min(k - low, high)
            if lo <= hi:
                p = prefixes[k]
                good += comb(rem, j1) * (p[hi+1] - p[lo])
        assert 0 <= good <= 3**rem
        result.append(comb(m, j0) * (3**rem - good))
    return result


def actual():
    # Check the compressed count against direct XOR shifts and multinomials.
    for m in (6, 12):
        direct = [0] * (m + 1)
        for hist in histograms(m, 4):
            if row(1, hist)[0]:
                direct[hist[0]] += multiplicity(hist)
        assert direct == exact_bad_by_zero_count(m)
    ell, c, w = 2, 4, 7
    n = ell + 2
    m = 144*n
    total = c**m
    by_j = exact_bad_by_zero_count(m)
    bad = sum(by_j)
    assert 0 < bad < total
    assert 2 * bad * 5**n <= 3 * total * 2**n
    for prefix, mask, yes in [('00', 1, False), ('10', 14, True)]:
        full = paid = 0
        for j, weight in enumerate(by_j):
            hits = m - j if yes else j
            path, calls = simulate([(True, 2 * hits > m, mask.bit_count())] * w,
                                   c, m, yes, 0 if yes else -1)
            full += weight * (path == 'full')
            paid += weight * calls
        assert full == (sum(by_j[m//2:]) if yes else bad)
        assert 0 < full and full * 4**n <= total
        assert 0 < paid <= 220 * total
        # total is a power of two. Report strict upper bounds from bit lengths.
        print(f"prefix={prefix}, exact count over 4^{m} samples, "
              f"0 < full probability < 2^-{2*m - full.bit_length()}, "
              f"0 < expected extra calls < 2^-{2*m - paid.bit_length()}")
    masks = [0] * 3 + [sum(1 << v for v in range(c) if (v & i).bit_count() % 2)
                       for i in (3, 2, 1)] + [15]
    assert simulate([row(k, (0, m, 0, 0)) for k in masks], c, m, True, 6) == ('middle', 4*m + c)
    # A weak majority preceding a strong honest witness really can force full search.
    weak = [1, 15] + [0] * 5
    assert simulate([row(k, (m, 0, 0, 0)) for k in weak], c, m, True, 1) == ('full', m+c+w*c)
    print("576 blocks: first selected witness with p=1/2 accepted; p=1/4 triggers full search on a yes input")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('assertions must be enabled')
    exhaustive(0, 288, 1)
    exhaustive(1, 432, 3)
    exhaustive(2, 6, 3)
    exhaustive(2, 12, 2)
    actual()
