"""Witness for Note 219. Rational inequalities and direct finite checks."""
from fractions import Fraction as F
from itertools import combinations
from math import comb


def check_layers():
    # Enumerate a small instance separately from the large-parameter bounds.
    cells = [3 << (2 * i) for i in range(4)]
    rows = [cells[0] | cells[1], cells[2] | cells[3]]
    cols = [cells[0] | cells[2], cells[1] | cells[3]]
    tags = [1 << i for i in range(8, 13)]
    layouts = [rows, rows, cells, cols, cols]
    for p in (2, 3):
        layers = []
        used = set()
        for layout, tag in zip(layouts, tags):
            sets = {x | opt for x in range(256) if x.bit_count() <= p
                    and any(x & block == x for block in layout) for opt in (0, tag)}
            assert 0 in sets
            assert all(x ^ (1 << i) in sets for x in sets for i in range(13) if (x >> i) & 1)
            maximal = {x for x in sets if not any(x != y and x & y == x for y in sets)}
            assert all(x & tag for x in maximal) and not maximal & used
            used.update(maximal)
            layers.append(sets)
        assert max(x.bit_count() for x in used) == p+1
        for a, b, c in combinations(layers, 3):
            assert a & c <= b
        left, right = layers[0] | layers[1], layers[3] | layers[4]
        formulas = [(left, rows, tags[0] | tags[1]), (right, cols, tags[3] | tags[4]),
                    (left & right, cells, 0)]
        # Weight 1/8. Multiply every partition sum by 8^(p+1).
        for mask in range(1 << 13):
            for family, blocks, tag_mask in formulas:
                exact = sum(8**(p+1-x.bit_count()) for x in family if x & mask == x)
                base = 8**p + sum(comb((block & mask).bit_count(), i) * 8**(p-i)
                                  for block in blocks for i in range(1, p+1))
                assert exact == (8 + (tag_mask & mask).bit_count()) * base
        print('toy rank', p+1, 'maximal faces', len(used), 'partition sums checked', 3 << 13)


def check_scales(r):
    # Exact integer and rational bounds. The real q and log are never rounded.
    a = 64*r*4**r
    rho, m = F(1, a), a//2-3
    d = 2**(6*r*r-1)
    p = d-1
    t = (2**(6*r+49)*r**6)**(5*r)*d**5
    n = (m*m+1)*t
    ell_hi = 8*r
    q_lo, q_hi = 2**(6*r), 2**(6*r+12)
    assert q_lo**r <= 2*d*a <= 2*d*a*ell_hi <= q_hi**r
    P_hi = 256*r*(5*r)*ell_hi*q_hi*a**3
    assert (4*P_hi+4)**(5*r) <= t
    Q_hi = F(2*d*a*ell_hi, q_lo)
    h_hi = Q_hi/n
    b_hi, b_lo = F(d, 16*a*n*q_lo), F(d, 16*a*n*q_hi)
    assert 4*ell_hi < rho*b_lo*t
    # At least this many grid entries on one assigned line after all omissions.
    line = (m*m*t-4*rho*n)/(2*m)
    x = line//p
    assert rho*(1+rho)*n <= p*x <= 2*rho*n
    assert h_hi*x < rho and p*x*(1-h_hi*x/2) > rho*n
    # Each whole line is dense for its own side.
    z = m*t//p
    assert m*t > rho*n/2 and p*z*(1-b_hi*z/2) >= (1-rho/8)*m*t
    # A full cell and extra points. Compare with every possible weighted choice.
    y = t//p
    lo = int(2*(1-2*rho)*t)
    assert rho**2*n/4 <= t <= lo <= n
    assert p*y*(1-b_hi*y/2) >= F(lo, 2)
    hi = 2*t+4*ell_hi/b_lo
    assert hi < (2+rho)*t
    assert (2+rho/2)*t < rho*n  # middle windows
    # Bounds in units of rho^2 n, rounded outwards to 9 decimal places.
    low = 10**9*lo//(rho**2*n)
    high = -((-10**9*hi)//(rho**2*n))
    assert low <= high
    print('r', r, 'log2(d)', 6*r*r-1, 'm', m, 'normalized size x 10^9', low, high)


if __name__ == '__main__':
    check_layers()
    for r in (5, 6, 7, 8, 9, 10, 12, 16, 24, 32):
        check_scales(r)
