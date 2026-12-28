"""Exact checks for the two orders of applying the five-system inequality."""
from itertools import product

NEEDED = 'a b c d ab ac ad bc bd acd bcd abcd'.split()
COPY = str.maketrans('ab', 'ef')
SWAP = str.maketrans('abef', 'bafe')
# Entries are indexed by subsets in binary order, little-endian a,b,c,d,e,f.
# Remaining coordinates are ignored when the table is extended to eight systems.
S92 = [0, 184, 183, 367, 183, 277, 277, 367, 183, 277, 277, 369, 273, 367, 367, 369,
       183, 311, 311, 439, 281, 375, 375, 439, 281, 375, 375, 441, 359, 439, 439, 441]
S84 = [0, 167, 169, 336, 167, 253, 254, 336, 168, 254, 254, 338, 250, 336, 336, 338,
       168, 287, 288, 400, 257, 343, 344, 400, 258, 344, 344, 402, 328, 400, 400, 402,
       168, 288, 289, 400, 258, 344, 345, 400, 258, 344, 344, 402, 328, 400, 400, 402,
       336, 408, 408, 410, 336, 408, 408, 410, 336, 408, 408, 410, 336, 408, 408, 410]
H84 = [0, 168, 169, 337, 168, 252, 253, 337, 169, 253, 253, 337, 253, 337, 337, 337]
S167 = [0, 333, 333, 666, 332, 503, 503, 670, 332, 503, 503, 666, 495, 666, 666, 670,
        332, 571, 571, 793, 511, 682, 682, 797, 511, 682, 682, 793, 650, 793, 793, 797,
        334, 571, 571, 793, 511, 682, 682, 797, 511, 682, 682, 793, 650, 793, 793, 797,
        666, 809, 809, 813, 666, 809, 809, 813, 666, 809, 809, 813, 666, 809, 809, 813]


def mask(x):
    return sum(1 << i for i, ch in enumerate('abcdefgh') if ch in x)


def vamos(m):
    return 0 if not m else 2 if m & (m-1) == 0 else 3 if m != 3 and bin(m).count('1') == 2 else 4


def cmi(s, x, y, z=''):
    return s(x+z) + s(y+z) - s(z) - s(x+y+z)


def zy(h):
    return (cmi(h, 'a', 'b') + 2*cmi(h, 'c', 'd', 'a') + cmi(h, 'c', 'd', 'b')
            + cmi(h, 'a', 'c', 'd') + cmi(h, 'a', 'd', 'c') - cmi(h, 'c', 'd'))


def five(s, a, b, c, d, e):
    terms = [(a, b, e), (a, e, c), (a, e, d), (b, e, c), (b, e, d),
             (a, e, b+c+d), (b, e, a+c+d), (c, d, a+e), (c, d, b+e), (c+d, e, a+b)]
    return sum(cmi(s, *arg) for arg in terms)


def sums(s):
    old = five(s, *'abcde') + 3*cmi(s, 'ab', 'f', 'cde')
    new = five(s, *'efcda') + 3*cmi(s, 'b', 'ef', 'acd')
    return old, new


def marginals(s):
    old = (s('ac')+s('ad')+s('bc')+s('bd')+3*s('abcd')-2*s('c')-2*s('d')
           -s('ab')-s('acd')-s('bcd')+2*s('ec')+2*s('ed')-s('e')-3*s('ecd'))
    new = (s('ec')+s('ed')+s('fc')+s('fd')-2*s('c')-2*s('d')-s('ef')-s('ecd')
           -s('fcd')+2*s('ac')+2*s('ad')-s('a')-3*s('acd')+3*s('abcd'))
    return old, new


def check_identities():
    # Evaluate linear forms on every basis vector, with S(empty) = h(empty) = 0.
    weights = [[0, 0], [0, 0], [0, 0]]
    for i in range(1, 64):
        s = lambda x: int(mask(x) == i)
        old, new = marginals(s)
        cond = s('abcdef') - s('cdef')
        assert sums(s) == (old - 3*cond, new - 3*cond)
        twice = new + marginals(lambda x: s(x.translate(SWAP)))[1] + cmi(s, 'a', 'b')
        for j, coeff in enumerate([old, new, twice]):
            if coeff:
                second = int(i >= 16)
                w = ''.join(k for k in 'abcdef' if mask(k) & i)
                base = w.translate(str.maketrans('ef', 'ab'))
                assert any(mask(base) == mask(v) for v in NEEDED)
                assert len(base) == len(set(base))
                if second:
                    assert not (set(w) & set("ab"))
                factor = 1 + 4 * second * len(set(w) & set('cd'))
                weights[j][second] += abs(coeff)*factor
    assert weights == [[14, 48], [15, 39], [29, 78]]
    for i in range(1, 16):
        h = lambda x: int(mask(x) == i)
        lifted = lambda x: h(x.translate(str.maketrans('ef', 'ab')))
        assert all(t - 3*(h('abcd')-h('cd')) == zy(h) for t in marginals(lifted))
    print('linear identities on 63 S and 15 h coordinates')
    print('first, second, independence', [x+[c] for x,c in zip(weights, [30,30,60])])


def check_table(t):
    assert t[0] == 0
    for i, j in product(range(len(t)), repeat=2):
        assert t[i] <= t[i | j]
        assert t[i] + t[j] >= t[i & j] + t[i | j]


def check_sample(short, target, err, loss, reduced=False):
    t = [short[i % len(short)] for i in range(256)]
    check_table(t)
    check_table(target)
    s = lambda x: t[mask(x)]
    h = lambda x: target[mask(x)]
    misses = []
    for w in NEEDED:
        assert abs(s(w) - h(w)) <= err
        v = w.translate(COPY)
        if abs(s(v) - h(w)) > (1+4*len(set(w) & set('cd')))*err:
            misses.append(v)
    assert misses == (['f', 'ef', 'fc', 'fd', 'fcd'] if reduced else [])
    assert h('abcd')-h('cd')-s('abcdef')+s('cdef') == 10*err
    assert zy(h) == -loss
    assert min(sums(s)) >= 0
    combined = zy(h) + zy(lambda x: h(x.translate(SWAP))) + cmi(h, 'a', 'b')
    if reduced:
        assert sums(s)[0] == 0
    else:
        assert sums(s)[1] == 0
        assert combined == -167*err + (1 if loss == 0 else 0)
        swapped = lambda x: s(x.translate(SWAP))
        assert sums(s)[1] + sums(swapped)[1] + cmi(s, 'a', 'b') == combined + 167*err
    print('ZY', zy(h), 'error', err, 'second marginals failing', misses, 'CMI sums', sums(s))


if __name__ == '__main__':
    check_identities()
    V = [vamos(m) for m in range(16)]
    H = [int(bool(m & mask('bd'))) for m in range(16)]
    B = [int(bool(m & mask('bdf'))) for m in range(64)]
    assert H84 == [84*v+h for v,h in zip(V,H)]
    assert zy(lambda x: H[mask(x.translate(SWAP))]) == 1
    check_sample(S92, [92*x for x in V], 1, 92, reduced=True)
    check_sample(S84, H84, 1, 84)
    check_sample(S167, [167*x for x in V], 2, 167)
    check_sample(B, H, 0, 0)
