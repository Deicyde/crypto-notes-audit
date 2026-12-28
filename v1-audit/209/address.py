"""Exact checks for Note 209. Uses only integer and rational arithmetic."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


def miss(w, k):
    answer = Q(1)
    for j in range(k+2):
        q = Q(1, 2**j)
        answer *= 1 - w*q*(1-q)**(w-1)
    return answer


def scales():
    small = [(miss(w, (w-1).bit_length()), w) for w in range(1, 64)]
    assert max(small) == (Q(5, 16), 2)
    assert sum(p == Q(5, 16) for p, w in small) == 1
    # For w >= 64 and 1/2 <= w/2^k <= 1 use just four scales.
    bounds = []
    for j in range(64, 128):
        factors = []
        for c in (4, 2, 1, Q(1, 2)):
            a, b = c*Q(j, 128), c*Q(j+1, 128)
            factors.append(1 - a*(1-b/64)**64)
        bounds.append(prod(factors))
    assert max(bounds) < Q(31, 100) < Q(5, 16)
    print('63 small weights, maximum 5/16 at 2')
    print('64 interval bounds, largest rounded up in millionths',
          -(-max(bounds)*10**6 // 1))
    # All digits full, all data set, r=4, s=16 and n=512.
    assert miss(480, 8) > Q(2, 5)
    assert miss(480, 9) < Q(3, 10)
    print('480 clashes, omitting the final sample gives error > 2/5 instead of < 3/10')


def lengths():
    # Source's particular choice, checked one binary length at a time.
    from math import isqrt
    for m in range(4, 2049):
        r = isqrt(m)+1
        assert r*2**r < max(25, 2**m)
        assert 2**(m+1) <= 2**(r*r)
        assert r+2*((r*comb(2**r, 2)-1).bit_length()+2)+1 <= 5*r+2*(r-1).bit_length()+3
    assert 3*2**3 == 24
    print('source: room first holds permanently at 25, through tested floor log 2048')
    for m in range(1, 32):
        assert (m+2)**2 <= 36*m
        assert m+1 < 2**m or (m == 1 and (2-1).bit_length() == 1)
    rows = [(32, 32, 12, 7), (33, 35, 11, 10), (36, 40, 13, 9),
            (41, 47, 13, 13), (48, 56, 14, 17), (57, 71, 16, 23),
            (72, 91, 19, 29), (92, 126, 22, 55), (127, 184, 26, 139),
            (185, 255, 32, 512)]
    assert [m for lo, hi, _, _ in rows for m in range(lo, hi+1)] == list(range(32, 256))
    for lo, hi, r, s in rows:
        d = r+5+2*(r*comb(s, 2)-1).bit_length()
        assert r*s < 2**lo and 2**(hi+1) <= s**r and d*d <= 36*lo
        print('floor log', lo, hi, 'digits', r, 'base', s, 'degree bound', d)


def truth(r, s):
    # An omitted address carries -1, while a data bit carries 0 or 1.
    codes = [sum(1 << (j*s+u) for j, u in enumerate(code))
             for code in product(range(s), repeat=r)]
    masks = [((1 << s)-1) << (j*s) for j in range(r)]
    k = (r*comb(s, 2)-1).bit_length()
    failures = [Q(0)] + [miss(w, k) for w in range(1, r*comb(s, 2)+1)]
    assert max(failures) <= Q(5, 16)
    states = []
    for x in range(1 << (r*s)):
        w = sum(comb((x & row).bit_count(), 2) for row in masks)
        selected = sum(1 << i for i, c in enumerate(codes) if x & c == c)
        exact = sum(1 << i for i, c in enumerate(codes) if x == c)
        states.append((w, selected, exact))
    checked = 0
    for data in product((-1, 0, 1), repeat=len(codes)):
        if max(data) < 0:
            continue
        ones = sum(1 << i for i, v in enumerate(data) if v == 1)
        accepted = 0
        for w, selected, exact in states:
            count = (ones & selected).bit_count()
            expected = bool(ones & exact)
            if w == 0:
                assert count == int(expected)
            else:
                assert not expected
            checked += 1
            accepted += expected
        assert accepted == ones.bit_count()
    print('digits', r, 'base', s, 'table/input pairs', checked)
    return checked


if __name__ == '__main__':
    scales()
    lengths()
    print('total table/input pairs', sum(truth(r, s) for r, s in [(1, 2), (1, 3), (2, 2), (2, 3)]))
