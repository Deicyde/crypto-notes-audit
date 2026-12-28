"""Direct link counts over F4 and F16. Exact field checks at q=65536."""
from itertools import combinations, product
from collections import Counter

if not __debug__:
    raise RuntimeError("Use assertions")


def field(q, modulus, generator):
    # Multiply by repeated addition to generate the full cycle, verifying
    # that every nonzero residue is a unit before using logarithm tables.
    def slow(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= modulus
        return c
    powers = [1]
    for _ in range(q-2):
        powers.append(slow(powers[-1], generator))
    assert slow(powers[-1], generator) == 1
    assert set(powers) == set(range(1, q))
    logs = {a: i for i, a in enumerate(powers)}
    def mul(a, b):
        return powers[(logs[a]+logs[b]) % (q-1)] if a and b else 0
    def div(a, b):
        assert b
        return powers[(logs[a]-logs[b]) % (q-1)] if a else 0
    bar = [powers[logs[a]*int(q**.5) % (q-1)] if a else 0 for a in range(q)]
    assert all(bar[bar[a]] == a for a in range(q))
    return mul, div, bar


def links(q, modulus, Is, all_planes):
    mul, div, bar = field(q, modulus, 2)
    m = q//2
    checked = 0
    for I in Is:
        good = set(map(bar.__getitem__, I))
        r, s = sorted(set(range(q))-I)[:2]
        pair = (1, r ^ s, mul(r, s), 0)
        planes = product(range(q), repeat=4) if all_planes else [pair]
        best = q**4
        for A, B, C, D in planes:
            if not (A or B):
                continue
            def poly(x):
                return mul(A, mul(x,x)) ^ mul(B,x) ^ C
            roots = {x for x in range(q) if not poly(x)}
            assert len(roots) <= 2
            # For each type-2 edge, count mismatches before its toggle.
            bad = Counter()
            chosen = 0
            for x, original, u, v in product(range(q), repeat=4):
                y = bar[original]
                b1 = (mul(A,v) ^ mul(B,u) ^ mul(C,y) ^ D) == 0
                i, j = u ^ mul(x,y), v ^ mul(mul(x,x),y)
                initial = b1 ^ (x in I and original in I)
                bad[x,i,j] += initial
                if (A,B,C,D) == pair:
                    d = j ^ mul(B,i)
                    b2 = (d == 0) if x in roots else (x in I and div(d, poly(x)) not in good)
                    chosen += initial ^ b2
            assert len(bad) == q**3
            err = sum(min(k, q-k) for k in bad.values())
            assert err == q**2 * (m*m + len(I & roots)-len(roots-I))
            if (A,B,C,D) == pair:
                assert roots == {r,s} and chosen == err
            best = min(best, err)
            checked += 1
        assert best == q**4//4-2*q**2
    print("q", q, "half sets", len(Is), "planes tested in total", checked,
          "minimum tested count per active link", best, "of", q**4)


links(4, 0b111, [set(s) for s in combinations(range(4),2)], True)
links(16, 0b10011, [set(range(8)), {x for x in range(16) if x.bit_count()%2}], False)
q = 1 << 16
mul, div, bar = field(q, 0x1100B, 2)
I = set(range(q//2))
r, s = q-2, q-1
hits = marked = outside = 0
for x in range(q):
    p = mul(x,x) ^ mul(r ^ s,x) ^ mul(r,s)
    assert p == mul(x ^ r, x ^ s)
    if p == 0:
        assert x in (r,s)
        hits += 1
    else:
        assert mul(div(1,p),p) == 1
        if x in I:
            marked += 1
        else:
            outside += 1
assert (hits, marked, outside) == (2,q//2,q//2-2)
d = q**4 * (q//2) * (marked*(q//2-1)+outside)
assert d == 2**109 - 2**80 and 119*q**7 < 1024*d and 8*d < q**7 < 9*d
print("q", q, "roots", hits, "marked nonroots", marked, "other nonroots", outside)
print("mismatches per sheet", d, "saved", q**7//8-d)
