"""Finite checks for degree, affine reparametrization and interpolation.
All probability comparisons use integer error counts."""
from collections import Counter
from math import comb, gcd


def walsh_order(f):
    h = list(f)
    step = 1
    while step < len(h):
        for i in range(0, len(h), 2 * step):
            for j in range(i, i + step):
                a, b = h[j], h[j + step]
                h[j], h[j + step] = a + b, a - b
        step *= 2
    return (len(h) // gcd(len(h), *h)).bit_length() - 1


def monomial_degree(f):
    h = list(f)
    for i in range(len(h).bit_length() - 1):
        for mask in range(len(h)):
            if mask >> i & 1:
                h[mask] -= h[mask ^ (1 << i)]
    terms = [(s, abs(c)) for s, c in enumerate(h) if s and c]
    if not terms:
        return 0
    return max(1, max(s.bit_count() - ((c & -c).bit_length() - 1) for s, c in terms))


def q(t):
    return comb(t, 2) % 2


def coords(z, m):
    u = linear = ip = 0
    for k in range(m):
        x, y = (z >> (2 * k)) & 1, (z >> (2 * k + 1)) & 1
        ip ^= x & y
        linear ^= (x ^ y) & (k % 2)
        u ^= (x + 2 * y) << (2 * k)
        if x ^ y:
            u ^= (1 << (2 * k)) - 1
    assert q(u.bit_count()) == ip ^ linear
    return u, linear, ip


def interpolation(m, w):
    lo = m - w + 1
    values = [q(t) for t in range(lo, lo + 2 * w)]
    # Coefficients on binomial(t, i) via the shifted Newton basis.
    coeff = [0] * (2 * w)
    for j in range(2 * w):
        for i in range(j + 1):
            coeff[i] += values[0] * (-1)**(j-i) * comb(lo + j - i - 1, j - i)
        values = [b - a for a, b in zip(values, values[1:])]
    assert all(c % (1 << max(0, i-w)) == 0 for i, c in enumerate(coeff))
    table = [sum(c * comb(t, i) for i, c in enumerate(coeff)) for t in range(2*m+1)]
    assert all(table[t] == q(t) for t in range(lo, m+w+1))
    return table


def test(m):
    size = 4**m
    rows = [coords(z, m) for z in range(size)]
    assert len({u for u, _, _ in rows}) == size
    bits = [b for _, _, b in rows]
    sign = [1 - 2*b for b in bits]
    assert walsh_order(bits) == (m+1 if m else 0)
    assert walsh_order(sign) == m
    if m:
        assert sum(bits) == size // 2 - (1 << (m-1))

    errors = []
    for w in range(1, m+1):
        table = interpolation(m, w)
        err = sum(comb(2*m, t) for t in range(2*m+1) if table[t] != q(t))
        tail = sum(comb(2*m, t) for t in range(m+w, 2*m+1))
        assert tail <= err <= 2*tail - comb(2*m, m+w)
        if w == m:
            assert err == 1
        errors.append(err)
        if m <= 4:
            counts = [0] * size
            for a in range(size):
                shifted = []
                for i, (u, linear, ip) in enumerate(rows):
                    polar = (u.bit_count() * a.bit_count() + (u & a).bit_count()) % 2
                    b = linear ^ q(a.bit_count()) ^ polar
                    p = table[(u ^ a).bit_count()]
                    result = 1-p if b else p
                    counts[i] += result != ip
                    shifted.append(result)
                assert monomial_degree(shifted) <= w
                assert walsh_order(shifted) <= w
            assert set(counts) == {err}
    print(f"m={m} size={size} degrees(bit,sign)=({walsh_order(bits)},{walsh_order(sign)}) "
          f"interpolation errors for w=1..m: {errors}")


if __name__ == "__main__":
    hist = Counter()
    for mask in range(1 << 16):
        f = [(mask >> i) & 1 for i in range(16)]
        d = monomial_degree(f)
        assert d == walsh_order(f)
        hist[d] += 1
    print("All four-variable Boolean tables by degree:", sorted(hist.items()))
    for m in range(9):
        test(m)
    print("For m=1..4 every shift and input tested, including exact pointwise error counts.")
