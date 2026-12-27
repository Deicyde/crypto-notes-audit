"""Exact overlap counts for the aligned extension of a binary code.
The small examples also directly enumerate all individual row states.
"""
from collections import Counter
from fractions import Fraction


def exact(m, k, code):
    u, v, c = 2**m, 2**(k-m), len(code)
    slots = u*v
    D, F, B = c*slots, slots+c-1, (u+c-1)*v
    full = (D**k-F**k)*sum((slots-1)**y.bit_count() for y in code)
    shared = 0
    for y in code:
        for z in code:
            if z & ~y:
                continue
            Y = ((u-1)*v)**z.bit_count() * (v-1)**(y^z).bit_count()
            J = F if y == z else v+c-1
            shared += Y * (D**k-F**k-B**m*D**(k-m)+J**m*F**(k-m))
    return full, shared


def enumerate_rows(m, k, code):
    # Form all possible word/word-prefix pairs from the actual row ORs.
    mask = 2**m - 1
    words = Counter({(0, 0): 1})
    for i in range(k):
        row = Counter((int(bool(b)) << i, int(i < m and bool(b & mask)) << i)
                      for b in range(2**k))
        more = Counter()
        for (y, z), ways in words.items():
            for (a, b), mult in row.items():
                more[y | a, z | b] += ways * mult
        # A nonzero full word bit outside m would violate the extended code.
        words = Counter({p: n for p, n in more.items() if p[0] <= mask})
    full = shared = 0
    for (y, z), count in words.items():
        if y not in code:
            continue
        flags = Counter({(False, False): count})
        for i in range(k):
            row = Counter((bool(sel) and t != y,
                           i < m and bool(sel & mask) and t != z)
                          for t in code for sel in range(2**k))
            more = Counter()
            for (f, g), ways in flags.items():
                for (a, b), mult in row.items():
                    more[f or a, g or b] += ways * mult
            flags = more
        full += flags[True, False] + flags[True, True]
        if z in code:
            shared += flags[True, True]
    return full, shared


def verify(m, code, name, compare=False):
    k = 3*m
    assert len(code) >= 2 and 0 in code and all(0 <= x < 2**m for x in code)
    d = min((a^b).bit_count() for a in code for b in code if a != b)
    assert d >= 2
    a, ab = exact(m, k, code)
    if compare:
        assert (a, ab) == enumerate_rows(m, k, code)
    assert 0 < ab < a
    assert d*a <= 8*2**m*(a-ab) and 2**m*(a-ab) <= (m+2)*a
    if k >= 3*m and m >= 6 and len(code) >= 4:
        u = 2**m
        w = max(x.bit_count() for x in code)
        assert (w*u-w*(w+1))*a <= (a-ab)*u**2 <= (w*u+2)*a
    scaled = Fraction(2**m*(a-ab), m*a)
    print(f"{name:10} m={m:2} k={k:3} d={d:2} enumerated={str(compare):5} "
          f"normalized_miss={float(scaled):.9f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for m in (2, 3, 4, 6, 8, 12, 16, 24, 32, 48):
        verify(m, {0, 2**m-1}, "repetition", m <= 4)
    for m in (3, 4, 5, 6, 7):
        verify(m, {a for a in range(2**m) if a.bit_count() % 2 == 0},
               "parity", m <= 4)
    for m in (6, 8, 12, 16, 24, 32, 48):
        half = 2**(m//2)-1
        verify(m, {0, half, half << (m//2), 2**m-1}, "two-block")
