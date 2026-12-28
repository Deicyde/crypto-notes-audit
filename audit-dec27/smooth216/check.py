"""Finite checks of arc overlap and pair counts. Use python3 -I -B check.py."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled")

q = F(4087, 4096)
letters = range(3)


def step(v, i):
    return v[1:] if v and v[0] == i else (i,) + v


def ball(r):
    out = [()]
    layer = out
    for _ in range(r):
        layer = [(i,) + v for v in layer for i in letters if not v or v[0] != i]
        out = out + layer
    assert len(out) == 3 * 2**r - 2
    return out


def distance(u, v):
    while u and v and u[-1] == v[-1]:
        u, v = u[:-1], v[:-1]
    return len(u) + len(v)


def arcs(w, n):
    # Expand the field recursion directly. An arc gets weight tau * beta**k.
    result = {}
    def add(v, i, k):
        if k == n:
            return
        assert (v, i) not in result
        assert distance(w, v) == k + 1
        result[v, i] = k
        for j in ((i+1) % 3, (i+2) % 3):
            add(step(v, j), j, k+1)
    for i in letters:
        add(step(w, i), i, 0)
    assert len(result) == 3*(2**n - 1)
    return result


def predicted(d, n):
    # Remove the common factor beta**d. No rounding of the square root.
    return sum((1 + (j == 0) + (j == d)) * (1 - q**max(0, n - max(j, d-j)))
               for j in range(d+1))


def test_arcs(r, limit):
    vertices = ball(r)
    checks = 0
    powers = [(q/2)**a * (1-q) for a in range(limit)]
    for n in range(limit+1):
        fields = {w: arcs(w, n) for w in vertices}
        reference = [predicted(d, n) for d in range(2*r+1)]
        for u, v in product(vertices, repeat=2):
            x, y = fields[u], fields[v]
            d = distance(u, v)
            terms = Counter(x[t] + y[t] - d for t in x.keys() & y.keys())
            assert all(e >= 0 and e % 2 == 0 for e in terms)
            actual = sum(count * powers[e//2] for e, count in terms.items())
            assert actual == reference[d]
            # Compare to the claimed covariance difference after dividing by beta**d.
            assert 0 <= (d+3) - actual <= (d+3) * q**(n-d)
            checks += 1
    print(f"Radius {r}, n=0..{limit} | {checks} ordered covariance comparisons")


def test_pairs():
    count = 0
    for r in range(9):
        vertices = ball(r)
        counts = Counter(distance(u, v) for u, v in product(vertices, repeat=2))
        assert set(counts) == set(range(2*r+1))
        for d, pairs in counts.items():
            h = d // 2
            candidates = 3 * 2**(r-h) - 2
            local = (2 * (candidates-1) * 2**(2*h) if d % 2 else
                     candidates * 6 * 2**(2*h-2) if h else candidates)
            assert pairs <= local <= 6 * 2**(r+h)
            count += pairs
    print(f"Radii 0..8 | {count} ordered pairs obey the middle-vertex and middle-edge counts")


def numerics():
    # Print outward enclosures in specified units using integer division.
    def enclose(name, num, den, top):
        a, b = divmod(num, den)
        assert b > 0 and a < top
        print(f"{name} | strictly between {a} and {a+1}")
    for r, n, scale, threshold, units in (
            (300, 2**18, 2**680, 256, "2^-680"), (242, 48000, 10**10, 3000, "10^-10")):
        assert (r + 10) % 2 == 0
        enclose(f"TV upper estimate, r={r}, n={n}, units {units}",
                23 * 2**((r+10)//2) * scale * 4087**n, 4096**n, threshold)
    e = 2**18 - 600
    enclose("Simple upper estimate, r=300, units 2^-527",
            3 * (3 * 2**300 - 2) * 64 * 4087**e * 2**527, 4096**e, 256)
    # Ratios in the earlier same-input cutoff proof.
    a = F(1, 2**416)
    m = 3 * 2**255 - 2
    lower = 2**160 * (F(672, 1000) * m * a - 576 * m**2 * a**2)
    upper = 2**160 * (3 * 2**254 - 2) * F(15, 14) * a
    assert upper < F(804, 1000) and lower > F(1007, 1000)
    print("Same-input label mismatch in units 2^-160 | upper at 254 < 0.804, lower at 255 > 1.007")


test_arcs(3, 8)
test_pairs()
numerics()
